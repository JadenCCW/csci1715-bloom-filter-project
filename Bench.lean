import BloomFilter.Packed

/-
  Small benchmark: build a filter from n keys, then query the same n keys,
  once with the packed version and once with the function model.

  Run with `lake exe bench`, or pass your own sizes: `lake exe bench 500 2000`.
-/

open BloomFilter

def width : Nat := 4096

-- simple hashes on Nat keys, good enough for timing
def mkHash (a b : Nat) : Nat → Fin width :=
  fun x => ⟨(x * a + b) % width, Nat.mod_lt _ (by decide)⟩

def hashes : Hashes Nat width :=
  [mkHash 2654435761 17, mkHash 40503 9973, mkHash 1103515245 12345]

-- how many of the keys 0..n-1 pass the query
def countHits (q : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).countP q

def packedRun (n : Nat) : Nat :=
  countHits (Packed.query hashes (Packed.build hashes (List.range n))) n

def modelRun (n : Nat) : Nat :=
  countHits (query hashes (build hashes (List.range n))) n

def time (label : String) (run : Nat → Nat) (n : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let hits := run n
  -- print the result before stopping the clock so the work is really done
  IO.print s!"  {label}: {hits}/{n} keys pass, "
  let stop ← IO.monoMsNow
  IO.println s!"{stop - start} ms"

def main (args : List String) : IO Unit := do
  let sizes := match args.filterMap String.toNat? with
    | [] => [1000, 2000, 4000]
    | ns => ns
  IO.println s!"{width} bits, {hashes.length} hashes"
  for n in sizes do
    IO.println s!"{n} keys: build, then {n} queries"
    time "packed" packedRun n
    time "model " modelRun n
