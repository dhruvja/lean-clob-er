import Lean
import LeanSVM

open Lean
open LeanSVM.Compiler

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

def main (args : List String) : IO UInt32 := do
  let (modStr, declStr, outPath, certify) ← match args with
    | [m, d, o] => pure (m, d, System.FilePath.mk o, true)
    | [m, d, o, "--fast"] => pure (m, d, System.FilePath.mk o, false)
    | _ =>
      IO.eprintln "Usage: build-clob <ModuleName> <EntrypointDecl> <out.so> [--fast]"
      return 1

  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  let localLib : System.FilePath := ".lake/build/lib/lean"
  let depLib   : System.FilePath := "../lean-svm/.lake/build/lib/lean"
  searchPathRef.set (localLib :: depLib :: sp)

  let env ← importModules #[{ module := parseName modStr }] {}
  let declName := parseName declStr
  if certify then
    match compileEntrypointCertified env declName {} with
    | .error err =>
      IO.eprintln s!"compile error ({declStr}): {err}"
      return 1
    | .ok res =>
      if let some p := outPath.parent then IO.FS.createDirAll p
      IO.FS.writeBinFile outPath res.elfBytes
      IO.println res.formatCertStats
      return 0
  else
    match compileEntrypoint env declName {} with
    | .error err =>
      IO.eprintln s!"compile error ({declStr}): {err}"
      return 1
    | .ok res =>
      if let some p := outPath.parent then IO.FS.createDirAll p
      IO.FS.writeBinFile outPath res.elfBytes
      IO.println res.formatStats
      return 0
