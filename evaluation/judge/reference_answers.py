"""Organizer-owned exact answers for the Stage 2 computation problem.

No contestant code, Lean elaboration, network, or third-party packages are used.
The answer bundle is prepared once per hidden plan and consumed before any
untrusted process starts. It is data, never a replacement for the kernel check.
"""

import hashlib
import json
import re
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

SCHEMA = "reference-answers-v1"
MAX_BUNDLE_BYTES = 8 * 1024 * 1024
OUTPUT_TYPES = {
    "keccak256": "Nat",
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


def compute_answer(problem, n):
    if problem not in OUTPUT_TYPES or type(n) is not int or n < 0:
        raise ValueError("unsupported reference problem or input")
    functions = {"keccak256": keccak256_reference}
    return functions[problem](n >> 32, n & MASK32)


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
