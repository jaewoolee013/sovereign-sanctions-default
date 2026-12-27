import LeanChecker
open Lean

-- Use the pinned checker entry point on each explicit target, bypassing
-- only recursive directory search. No project source is imported here.
#eval show IO Unit from do
  let path ← IO.getEnv "QR_MODULE_LIST"
  let some path := path | throw (IO.userError "set QR_MODULE_LIST")
  for m in (← IO.FS.readFile path).splitOn "\n" do
    if m.isEmpty then continue
    replayFromImports m.toName
    IO.println s!"REPLAY_OK {m}"
