import Orienteering.BandAxisCover

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {gs hs : List (Group V)} {as' bs' : Group V → Pairs V}
    {ds : Pairs V} {d₀ : Layout V}

omit [DecidableEq V] in
/-- Ignore steps outside the early blocks by setting their price
to zero. A comparison path of a flow task never uses such a step.
Only this proof restricts the comparison walk. -/
theorem restrict_reference (h : Batch.Contained ds es) (sub : es.Sublist qs)
    (early : Cuts.Covered I A t ds) :
    ∃ rs, rs.Sublist qs ∧ Cuts.Covered I A t rs ∧ Batch.Contained ds rs := by
  classical
  let ok (e : V × V) := decide (Cuts.Together I A t e.1 e.2)
  have legal : ds.filter ok = ds :=
    List.filter_eq_self.mpr (fun _ m => decide_eq_true (early _ m))
  refine ⟨_,(List.filter_sublist (p := ok) (l := es)).trans sub,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2,?_⟩
  intro f nn sym
  let price (e : V × V) := if ok e then f e else 0
  have eq (xs : Pairs V) : total price xs = total f (xs.filter ok) := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [total,ih]
      cases val : ok e <;> simp [List.filter,price,val,total,Rat.zero_add]
  have sp (x y : V) : price (x,y) = price (y,x) := by
    have iff : Cuts.Together I A t x y ↔ Cuts.Together I A t y x :=
      ⟨fun h => h.symm,fun h => h.symm⟩
    simp [price,ok,iff,sym x y]
  have bound := h price (fun e => by unfold price; split; exact nn e; exact Rat.le_refl) sp
  rwa [eq,eq,legal] at bound

theorem local_reference
    (pl : Placement J w.fixed (plan s J w) (board s J w) g t rad κ α β
      (feeL s.x β) (feeR s.y β) w.anchors walks n)
    (nn : 0 ≤ rad+t+κ) (sub : es.Sublist qs)
    (h : Batch.Contained ((board s J w).groups.flatMap walks) es) :
    ∃ rs, rs.Sublist qs ∧ Cuts.Covered J w.fixed t rs ∧
      Batch.Contained ((board s J w).groups.flatMap walks) rs := by
  apply restrict_reference h sub
  intro e m
  obtain ⟨j,mj,me⟩ := List.mem_flatMap.mp m
  exact (pl.early nn e (.inr ⟨_,mj,(pl.comp _ mj).2 _ me⟩)).1

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
