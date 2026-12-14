import Orienteering.BandSearchPrepare

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Whole.Sweep.Metered Poly
variable (s : Settings V) (I : Instance V) (w : Guess V)

def size (M U m N : Nat) := N + guessesBound M U N + m

theorem active_count : (active s I).length ≤ guessesBound s.M s.U I.vertices.length :=
  Nat.le_trans (List.length_filter_le ..) (guesses_count ..)

theorem sizes : Param.Size (taskList s I) s.m (size s.M s.U s.m I.vertices.length) := by
  have h := active_count s I
  unfold taskList size
  constructor
  · rw [List.length_map]; omega
  · omega
  intro j m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  change I.vertices.length ≤ _
  omega

structure Row (V : Type) where
  pins : List Bool
  masks : List (V → Bool)
  prices : List ((Rat × Rat) × Growth.Record V × Growth.Record V)

def evaluate (jobs : List Job) : Meter.Result (Row V) :=
  let pins := Meter.walk (flag w) I.vertices
  let masks := Fields.catalog I w.fixed jobs s.limit (mesh s I) s.m
  let pairs := Fields.runJob jobs s.limit (mesh s I) s.m (job I w.fixed)
  ⟨⟨pins.out,masks.out,pairs.out⟩,pins.work+masks.work+pairs.work+8⟩

theorem evaluate_eq (jobs : List Job) :
    (evaluate s I w jobs).out = ⟨I.vertices.map w.fixed,
      Cuts.catalog I w.fixed jobs s.limit (mesh s I) s.m,
      (neighbors (grid jobs s.limit (mesh s I) s.m)).map (Windows.capture I w.fixed)⟩ := by
  simp only [evaluate,Meter.walk_out,flag_eq,Fields.catalog_eq,Fields.runJob_eq]
  rfl

def rowCost (M U m N : Nat) :=
  let big := size M U m N
  N*(2*M+2*U+4+2)+1 + Fields.catalogCost N m big + Fields.jobCost big + 8

theorem evaluate_le (mem : w ∈ active s I) :
    (evaluate s I w (taskList s I)).work ≤ rowCost s.M s.U s.m I.vertices.length := by
  have b := (guess_mem I).mp (List.mem_filter.mp mem).1
  have inJ : job I w.fixed ∈ taskList s I := List.mem_map.mpr ⟨_,mem,rfl⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Meter.walk_work _ _ (fun x _ => flag_le b x))
    (Fields.catalog_le I w.fixed (sizes s I) s.limit (mesh s I)))
    (Fields.runJob_le (sizes s I) s.limit (mesh s I) _ inJ)) _

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
