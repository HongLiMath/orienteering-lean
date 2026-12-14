import Orienteering.MixRates

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


/-- At a set D, include together the incidence cost, the chain of the
next deletion, the discount for H, and the saving from truncation. -/
def bill (es H : Pairs V) (anchors : List V) (X F S : Region V) (v : V) (D : Region V) :=
  count D es + 2*onChain S v D + 2*unit H anchors D + 2*surrounds X D - 2*met F D

omit [DecidableEq V] in
theorem count_bounds (D : Region V) (es : Pairs V) :
    0 ≤ count D es ∧ count D es ≤ (es.length : Rat) := by
  induction es with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons e es ih =>
    change 0 ≤ indicator D e + count D es ∧ indicator D e + count D es ≤ _
    rw [List.length_cons,Rat.natCast_add]
    unfold indicator
    split <;> grind

theorem signed (paths : Anchored I A H anchors) (root : F x) (avoid : ¬ S x)
    (X : Region V) (v : V) (size : es.length ≤ n) :
    Timed.Signed (bill es H anchors X F S v) ((n : Rat) + 6) := by
  have nn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
  refine ⟨by grind,?_,?_⟩
  · have nil : count full es = 0 := by
      refine Eq.trans (congr_total _ ?_) (sum_zero _)
      intro e _
      simp [indicator,full]
    have out : ¬ (Prune.Sub full S ∧ full v) := fun a => avoid (a.1 trivial)
    have no : ¬ credit H anchors full := by
      rintro ⟨⟨w,m,_⟩,away⟩
      obtain ⟨z,mz,_⟩ := paths w m
      exact away ⟨z,mz,trivial⟩
    rw [bill,nil,onChain,if_neg out,unit,if_neg no,surrounds,weightOf,if_pos (show Prune.Sub X full from fun _ _ => trivial),
      met,if_pos (show hits F full from ⟨x,root,trivial⟩)]
    grind
  intro D
  have c := count_bounds D es
  have le := Rat.natCast_le_natCast.mpr size
  have cap {P : Prop} [Decidable P] : 0 ≤ (if P then (1 : Rat) else 0) ∧
      (if P then (1 : Rat) else 0) ≤ 1 := by split <;> decide
  have a : 0 ≤ onChain S v D ∧ onChain S v D ≤ 1 := cap
  have b : 0 ≤ unit H anchors D ∧ unit H anchors D ≤ 1 := cap
  have e : 0 ≤ surrounds X D ∧ surrounds X D ≤ 1 := cap
  have f : 0 ≤ met F D ∧ met F D ≤ 1 := cap
  unfold bill
  grind

theorem bill_at (q : State V) (t : Rat) (es H : Pairs V) (anchors : List V)
    (X F S : Region V) (v : V) :
    period q t (bill es H anchors X F S v) =
      period q t (fun D => count D es) + 2*period q t (onChain S v) +
      2*period q t (unit H anchors) + 2*period q t (surrounds X) - 2*period q t (met F) := by
  unfold period
  rw [← total_scale,← total_scale,← total_scale,← total_scale,
    ← add_sum,← add_sum,← add_sum,← sum_sub]
  apply congr_total
  intro r _
  unfold bill
  grind

theorem bill_total (fs : List (Frame V)) (es H : Pairs V) (anchors : List V)
    (X F S : Region V) (v : V) :
    prices fs (bill es H anchors X F S v) =
      prices fs (fun D => count D es) + 2*prices fs (onChain S v) +
      2*prices fs (unit H anchors) + 2*prices fs (surrounds X) - 2*prices fs (met F) := by
  unfold prices
  rw [← total_scale,← total_scale,← total_scale,← total_scale,
    ← add_sum,← add_sum,← add_sum,← sum_sub]
  exact congr_total _ (fun _ _ => bill_at ..)


end

end Mix

end Orienteering.Growth.Completion
