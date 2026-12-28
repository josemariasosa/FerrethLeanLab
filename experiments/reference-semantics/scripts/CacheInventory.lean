import Cache.Hashing

open Lean Cache IO Hashing

def main (args : List String) : IO Unit := CacheM.run do
  if args.isEmpty then throw (IO.userError "explicit cache roots required")
  let roots ← parseArgs ("inventory" :: args)
  if roots.size != args.length then throw (IO.userError "cache root resolution mismatch")
  let memo ← getHashMemo roots
  for root in roots.keys do
    unless memo.hashMap.contains root do
      throw (IO.userError s!"cache root absent: {root}")
  let filtered ← memo.filterByRootModules roots.keys
  for (mod, hash) in filtered.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    IO.println s!"CACHE_OBJECT {mod} {hash.asLTar}"

