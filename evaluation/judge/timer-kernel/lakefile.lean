import Lake

open System Lake DSL

package kernel where
  version := v!"0.1.0"

-- scripts/setup.sh builds this package beside its patched lean4export checkout
-- and replaces this requirement with that local path.
require lean4export from git
  "https://github.com/leanprover/lean4export" @
    "26cd00e9c7aee06dffe313226ada0edafb58a717"

target timerControlO pkg : FilePath := do
  let objectFile := pkg.buildDir / "c" / "timer_control.o"
  let sourceJob ← inputTextFile <| pkg.dir / "timer_control.c"
  let lean ← getLeanInstall
  buildO objectFile sourceJob #["-I", lean.includeDir.toString]

extern_lib leanKernelTimerControl pkg := do
  let objectFile ← timerControlO.fetch
  buildStaticLib
    (pkg.staticLibDir / nameToStaticLib "lean_kernel_timer_control")
    #[objectFile]

@[default_target]
lean_exe kernel where
  root := `Main
