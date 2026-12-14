import Orienteering.ParallelLine

namespace Orienteering.Program.Parallel

open DP
variable {V : Type} {I : Instance V} {a b : V} {f : Nat → Nat}
    {s : Slot V} {e : Arc V} {l : Line V} {lam δ q x fee R : Rat}
    {slots : List (Slot V)} {z : Stage V} {ss : List (Stage V)}
    {N M : Network V} {i j n : Nat}

structure Embeds (N M : Network V) (f : Nat → Nat) : Prop where
  first : f 0 = 0
  last : f N.sink = M.sink
  includeArc : ∀ e ∈ N.arcs, arc f e ∈ M.arcs

theorem Embeds.joins (h : Embeds N M f) (r : Joins N i j slots) :
    Joins M (f i) (f j) (slots.map (slot f)) := by
  induction r with
  | empty => exact .empty _
  | next menu _ ih =>
    refine .next ?_ ih
    intro e m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,c⟩ := menu z mz
    exact ⟨h.includeArc z a,congrArg f b,congrArg f c⟩

theorem totals_map {U : Type} (g : U → U) (w : U → Rat)
    (same : ∀ a, w (g a) = w a) (us : List U) : total w (us.map g) = total w us := by
  induction us with
  | nil => rfl
  | cons a us ih => rw [List.map_cons,total,total,same,ih]

theorem low (f : Nat → Nat) (ss : List (Slot V)) :
    lo (ss.map (slot f)) = lo ss :=
  totals_map (slot f) (fun z => z.before.credit) (fun _ => rfl) ss

theorem high (f : Nat → Nat) (ss : List (Slot V)) :
    hi (ss.map (slot f)) = hi ss :=
  totals_map (slot f) (fun z => z.after.credit) (fun _ => rfl) ss

theorem linked (f : Nat → Nat) (c : Chain q x ss) :
    Chain q x (ss.map (stage f)) := by
  induction c with
  | done a => exact .done a
  | @step z rest _ ih =>
    rw [List.map_cons,← low f z.slots]
    apply Chain.step (s:=stage f z)
    exact (high f z.slots).symm ▸ ih

theorem Embeds.prove (h : Embeds N M f) (ok : StageProof I N n q x fee R z) :
    StageProof I M n q x fee R (stage f z) := by
  obtain ⟨⟨t,ls,nn,pr,sl,good,ref,co,room⟩,goal,charge,j,len⟩ := ok
  have path := h.joins j
  rw [h.first,h.last] at path
  refine ⟨⟨t,ls.map (line f),nn,pr,?_,?_,?_,?_,?_⟩,?_,charge,path,?_⟩
  · change z.slots.map (slot f) = _
    rw [sl,List.map_map,List.map_map]
    rfl
  · intro l m
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp m
    exact verified f (good l ml)
  · exact (totals_map (line f) Line.reference (fun _ => rfl) _).trans ref
  · exact (totals_map (line f) Line.connector (fun _ => rfl) _).trans co
  · rw [totals_map (line f) Line.error (fun _ => rfl),totals_map (line f) Line.saving (fun _ => rfl)]
    exact room
  · exact (totals_map (slot f) Slot.target (fun _ => rfl) _).trans goal
  · simpa only [stage,List.length_map] using len

end Orienteering.Program.Parallel
