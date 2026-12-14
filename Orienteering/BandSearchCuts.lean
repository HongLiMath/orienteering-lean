import Orienteering.BandSearchRoutes

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

variable (s : Settings V) (I : Instance V) (w : Guess V)
open Carve.Band.Boundary

def cuts := (active s I).flatMap fun w =>
  Cuts.catalog I w.fixed (taskList s I) s.limit (mesh s I) s.m

theorem listed_cut (bound : Bounded s.M s.U w) (fixed : w.fixed s.x)
    (protect : Pairs V)
    (h : Cuts.Around I s.x s.y ρ zs protect (Cuts.catalog I w.fixed (taskList s I)
      s.limit (mesh s I) s.m)) :
    Cuts.Around I s.x s.y ρ zs protect (cuts s I) := by
  obtain ⟨f,m,ok⟩ := h
  have hit : w ∈ active s I := List.mem_filter.mpr ⟨(guess_mem I).mpr bound,fixed⟩
  exact ⟨f,List.mem_flatMap.mpr ⟨_,hit,m⟩,ok⟩

theorem fee_bound (bp : 0 ≤ β) (x y : V) (gs : List (Gap.Slot V)) :
    total (feeL x β) gs + total (feeR y β) gs ≤ (gs.length:Rat)*(1010*β) := by
  induction gs with
  | nil => simp only [List.length_nil,total]; grind
  | cons j gs ih =>
    rw [total,total,List.length_cons,Rat.natCast_add]
    simp only [feeL,feeR] at ih ⊢
    split <;> split <;> grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
