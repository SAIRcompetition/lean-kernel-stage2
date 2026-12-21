"""Organizer-owned exact answers for the Stage 2 computation problems.

No contestant code, Lean elaboration, network, or third-party packages are used.
The answer bundle is prepared once per hidden plan and consumed before any
untrusted process starts. It is data, never a replacement for the kernel check.
"""

import decimal
import hashlib
import itertools
import json
import math
import re
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

SCHEMA = "reference-answers-v1"
MAX_BUNDLE_BYTES = 8 * 1024 * 1024
OUTPUT_TYPES = {
    "keccak256": "Nat",
    "divisorsum": "Nat",
    "bell": "Nat",
    "tau": "Int",
}

MASK32 = (1 << 32) - 1


def packed(scale, seed):
    return (scale << 32) | seed


MASK64 = (1 << 64) - 1
KECCAK_ROUND_CONSTANTS = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)
# Rotation offset of lane (x, y), indexed x + 5 * y.
KECCAK_ROTATIONS = (
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
    41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
)


def keccak_f1600(lanes):
    """Keccak-f[1600] on 25 lanes, lane (x, y) at index x + 5 * y (FIPS 202)."""
    a = list(lanes)
    for constant in KECCAK_ROUND_CONSTANTS:
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ ((c[(x + 1) % 5] << 1 | c[(x + 1) % 5] >> 63) & MASK64)
             for x in range(5)]
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                lane, offset = a[x + 5 * y] ^ d[x], KECCAK_ROTATIONS[x + 5 * y]
                b[y + 5 * ((2 * x + 3 * y) % 5)] = (
                    (lane << offset | lane >> (64 - offset)) & MASK64)
        a = [b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y])
             for y in range(5) for x in range(5)]
        a[0] ^= constant
    return a


def keccak256(message):
    """Original Keccak-256 as used by Ethereum (padding 0x01 ... 0x80), not SHA3-256."""
    padded = bytearray(message) + b"\x01"
    padded += bytes(-len(padded) % 136)
    padded[-1] |= 0x80
    state = [0] * 25
    for offset in range(0, len(padded), 136):
        for j in range(17):
            state[j] ^= int.from_bytes(padded[offset + 8 * j:offset + 8 * j + 8], "little")
        state = keccak_f1600(state)
    return b"".join(lane.to_bytes(8, "little") for lane in state[:4])


def keccak256_reference(steps, seed):
    words = []
    state = seed & MASK32
    for _ in range(8):
        state = (1664525 * state + 1013904223) & MASK32
        words.append(state)
    digest = b"".join(word.to_bytes(4, "big") for word in words)
    for _ in range(steps):
        digest = keccak256(digest)
    return int.from_bytes(digest, "big")


# divisorsum: D(n) = sigma_0(1) + ... + sigma_0(n).
def divisorsum_reference(n):
    """D(n) by the hyperbola identity D(n) = 2 * T - s * s, s = isqrt(n),
    T = sum_{x <= s} n // x, with T counted row by row: rows y > c (c about
    16 * n^(1/3)) by the convex-hull walk of R. Sladkey (arXiv:1206.3369),
    rows y <= c directly.  About 2 * 10^7 Python steps at n = 4 * 10^18."""
    if n <= 0:
        return 0
    s = math.isqrt(n)
    c = 16 * round(n ** (1.0 / 3.0))
    if c >= s:
        return 2 * sum(n // x for x in range(1, s + 1)) - s * s
    # (x, y) is the lattice point just above the hyperbola x * y = n in row
    # y = s + 1; vectors (dx, dy) step to (x + dx, y - dy).
    x = n // s
    y = n // x + 1
    t = 0
    stack = [(1, 0), (1, 1)]
    while True:
        lx, ly = stack.pop()
        # Follow the hull edge (lx, ly) while it stays above the hyperbola;
        # each step counts the lattice points of rows y - ly .. y - 1.
        while (x + lx) * (y - ly) > n:
            t += x * ly + (ly + 1) * (lx - 1) // 2
            x += lx
            y -= ly
        if y <= c:
            break
        # Find the next hull edge by Stern-Brocot refinement.
        rx, ry = lx, ly
        while True:
            lx, ly = stack[-1]
            if (x + lx) * (y - ly) > n:
                break
            rx, ry = lx, ly
            stack.pop()
        while True:
            mx, my = lx + rx, ly + ry
            if (x + mx) * (y - my) > n:
                stack.append((mx, my))
                lx, ly = mx, my
            else:
                if (x + mx) * (x + mx) * ly >= n * lx:
                    break
                rx, ry = mx, my
    t += sum(n // k for k in range(1, y))
    return 2 * t - s * s


# bell: Nat.bell m % p for n = p * 2^64 + m, by Touchard's congruence when p is prime.
BELL_DIRECT_LIMIT = 5000  # largest m computed directly when p is not prime


def _bell_is_prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def _bell_prefix_mod(p, count):
    """B(0), ..., B(count - 1) modulo p (p >= 1) by the Bell triangle."""
    bells = [1 % p]
    row = [1 % p]
    for _ in range(1, count):
        row = [x % p for x in itertools.accumulate([row[-1]] + row)]
        bells.append(row[0])
    return bells


def _bell_exact(m):
    """Exact B(m) by the Bell triangle (small m only)."""
    row = [1]
    for _ in range(m):
        row = list(itertools.accumulate([row[-1]] + row))
    return row[0]


def _bell_x_power_mod(p, m):
    """Coefficients of x^m mod (x^p - x - 1) over F_p (p prime), square-and-multiply.

    Polynomials are multiplied as packed integers, one coefficient per `nbytes` bytes;
    a product coefficient is at most p * (p - 1)^2 < p^3."""
    nbytes = (3 * p.bit_length() + 8) // 8 + 1

    def square(a):
        packed = int.from_bytes(b"".join(c.to_bytes(nbytes, "little") for c in a), "little")
        raw = (packed * packed).to_bytes(nbytes * (2 * p - 1), "little")
        return [int.from_bytes(raw[i * nbytes:(i + 1) * nbytes], "little")
                for i in range(2 * p - 1)]

    def reduce(c):
        """Reduce a list of length <= 2p - 1 modulo x^p - x - 1 and p."""
        c = c + [0] * (2 * p - 1 - len(c))
        for k in range(2 * p - 2, p - 1, -1):  # x^k = x^(k-p+1) + x^(k-p)
            c[k - p] += c[k]
            c[k - p + 1] += c[k]
        return [x % p for x in c[:p]]

    a = [1] + [0] * (p - 1)
    for bit in bin(m)[2:]:
        a = reduce(square(a))
        if bit == "1":
            a = reduce([0] + a)
    return a


def bell_mod_prime(p, m):
    coeffs = _bell_x_power_mod(p, m)
    return sum(c * b for c, b in zip(coeffs, _bell_prefix_mod(p, p))) % p


def bell_reference(n):
    p, m = n >> 64, n & MASK64
    if _bell_is_prime(p):
        return bell_mod_prime(p, m)
    if p == 1:
        return 0
    if m <= BELL_DIRECT_LIMIT:
        return _bell_exact(m) % p if p else _bell_exact(m)
    raise ValueError("bell reference: p must be prime unless m is small")


# tau: Ramanujan's tau(n), the coefficient of q^n in q * prod (1 - q^k)^24.
_TAU_CTX = decimal.Context(prec=decimal.MAX_PREC, Emax=decimal.MAX_EMAX,
                       Emin=decimal.MIN_EMIN, traps=[decimal.Inexact, decimal.Rounded])


def _tau_slot_digits(n):
    # |tau(m)| <= d(m) m^(11/2) <= 2 m^6 for m >= 1 (Deligne's bound, d(m) <= 2 sqrt(m)).  The decoding needs
    # every |tau(m)| (m <= n) below B / 2 with room for the lower slots' borrow.
    return len(str(max(n, 2) ** 6)) + 2


def _tau_low_digits(x, width):
    """x mod 10^width for a Decimal integer x (possibly negative), as a digit string."""
    s = format(x, "f")
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    s = s[-width:].rjust(width, "0")
    if neg and s.strip("0"):
        # 10^width - s, computed exactly
        r = _TAU_CTX.subtract(_TAU_CTX.scaleb(decimal.Decimal(1), width), decimal.Decimal(s))
        s = format(r, "f").rjust(width, "0")
    return s


def tau_reference(n):
    if type(n) is not int or n < 0:
        raise ValueError("tau needs a natural number")
    if n == 0:
        return 0
    d = _tau_slot_digits(n)
    width = d * n
    # J = sum (-1)^k (2k+1) q^(k(k+1)/2), terms with exponent < n, as digit strings.
    pos = bytearray(b"0" * width)
    neg = bytearray(b"0" * width)
    k = 0
    while k * (k + 1) // 2 < n:
        e = k * (k + 1) // 2
        coef = str(2 * k + 1).rjust(d, "0").encode()
        target = pos if k % 2 == 0 else neg
        end = width - d * e
        target[end - d:end] = coef
        k += 1
    j = _TAU_CTX.subtract(decimal.Decimal(pos.decode()), decimal.Decimal(neg.decode()))
    j = decimal.Decimal(_tau_low_digits(j, width))
    j2 = decimal.Decimal(_tau_low_digits(_TAU_CTX.multiply(j, j), width))
    j4 = decimal.Decimal(_tau_low_digits(_TAU_CTX.multiply(j2, j2), width))
    j8 = _TAU_CTX.multiply(j4, j4)
    # balanced decoding of slot n-1: add B^(n-1)/2 to absorb the borrow of lower slots
    half = _TAU_CTX.scaleb(decimal.Decimal(5), d * (n - 1) - 1) if n > 1 else decimal.Decimal(0)
    y = _tau_low_digits(_TAU_CTX.add(j8, half), width)
    u = int(y[:d])
    b = 10 ** d
    return u - b if 2 * u >= b else u


def compute_answer(problem, n):
    if problem not in OUTPUT_TYPES or type(n) is not int or n < 0:
        raise ValueError("unsupported reference problem or input")
    if problem == "keccak256":
        return keccak256_reference(n >> 32, n & MASK32)
    functions = {"divisorsum": divisorsum_reference, "bell": bell_reference,
                 "tau": tau_reference}
    return functions[problem](n)


def canonical_bytes(bundle):
    return json.dumps(bundle, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def prepare(problem, inputs, spec_sha256):
    if problem not in OUTPUT_TYPES:
        raise ValueError("unsupported reference problem")
    bundle = {
        "schema": SCHEMA, "problem": problem, "spec_sha256": spec_sha256,
        "answers": [
            {"n": n, "type": OUTPUT_TYPES[problem], "value": str(compute_answer(problem, n))}
            for n in inputs
        ],
    }
    validate(bundle, problem, inputs, spec_sha256)
    return bundle


def validate(bundle, problem, inputs, spec_sha256):
    """Reject mismatched, missing, duplicate, or noncanonical answers before judging."""
    if (not isinstance(bundle, dict)
            or set(bundle) != {"schema", "problem", "spec_sha256", "answers"}
            or bundle["schema"] != SCHEMA or bundle["problem"] != problem
            or bundle["spec_sha256"] != spec_sha256
            or not re.fullmatch(r"[0-9a-f]{64}", spec_sha256)
            or problem not in OUTPUT_TYPES
            or not isinstance(bundle["answers"], list)
            or len(bundle["answers"]) != len(inputs)
            or not inputs or len(set(inputs)) != len(inputs)):
        raise ValueError("reference answers do not match the problem, specification, or plan")
    values = {}
    for n, answer in zip(inputs, bundle["answers"]):
        if (not isinstance(answer, dict) or set(answer) != {"n", "type", "value"}
                or type(answer["n"]) is not int or answer["n"] != n
                or answer["type"] != OUTPUT_TYPES[problem]
                or not isinstance(answer["value"], str)
                or not re.fullmatch(r"0|[1-9][0-9]*|-[1-9][0-9]*", answer["value"])
                or (answer["type"] == "Nat" and answer["value"].startswith("-"))):
            raise ValueError("reference answer has an invalid coordinate, type, or literal")
        values[n] = answer["value"]
    if len(canonical_bytes(bundle)) > MAX_BUNDLE_BYTES:
        raise ValueError("reference answer bundle is too large")
    return values


def seal(bundle):
    return {"contract": SCHEMA, "sha256": hashlib.sha256(canonical_bytes(bundle)).hexdigest(),
            "spec_sha256": bundle["spec_sha256"], "count": len(bundle["answers"])}
