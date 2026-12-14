import Orienteering.BandOrdinary

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

/-- The final multiplier retains every positive reward, for *any*
virtual edges produced at that multiplier. The proof uses only the
deadline and the saturation of deleted blocks. -/
theorem terminal (J : Instance V) (start : A x) (H : List (V × V))
    (pos : 0 ≤ lam) (high : upper J (cap J x) ≤ lam) (vs : List V) :
    value J vs ≤ value J (Growth.Completion.keep J H (Growth.run J A lam).periods) := by
  have hist := (record J A pos).1
  obtain ⟨rows,l⟩ := hist.ledger
  have survives (z : V) (p : 0 < J.w z) :
      z ∈ Growth.Completion.keep J H (Growth.run J A lam).periods := by
    apply Classical.byContradiction
    intro missed
    obtain ⟨D,rule,inside,_⟩ := (Growth.Completion.pruned hist H).all.cover
      (x:=z) trivial missed
    have low := l.rule_full rule z inside
    have up := l.row_time hist z
    have stop := hist.deadline start (cap_bound J x)
    have price := Rat.mul_le_mul_of_nonneg_right high (J.positive z)
    have paid := upper_high J (cap J x) z p
    grind
  rw [Strip.same_value,Strip.same_value]
  apply Prune.Path.compare_sum
  intro z _
  have := J.positive z
  by_cases p : 0 < J.w z
  · simp only [if_pos (survives z p)]
    split <;> grind
  split <;> split <;> grind

def rates (J : Instance V) (A : V → Bool) (x : V) (m : Nat) :=
  let D := cap J x
  grid [job J A] D (D/((m+1:Nat):Rat)) (m+1)

def level (J : Instance V) (A : V → Bool) (x : V) (Z : Zone V)
    (ds : List (V × V)) (h : Nat) (l : Rat) :=
  let H := arcs (solve J x A l Z ds h)
  value J (Growth.Completion.keep J H (Growth.run J A l).periods)

/-- No monotonicity in the multiplier is required. In particular the
computed flow is allowed to change from one grid point to the next. -/
theorem bracket (J : Instance V) (start : A x) (Z : Zone V)
    (ds : List (V × V)) (h m : Nat) (vs : List V) :
    let f := level J A x Z ds h
    value J vs ≤ f 0 ∨
      ∃ l r, Consecutive (rates J A x m) l r ∧ 0 ≤ l ∧ l ≤ r ∧
        f l < value J vs ∧ value J vs ≤ f r := by
  intro f
  by_cases low : value J vs ≤ f 0
  · exact .inl low
  right
  let D := cap J x
  let js := [job J A]
  have here : job J A ∈ js := .head _
  have hi : value J vs ≤ f (top D js) :=
    terminal J start _ (top_nonnegative D js) (top_bound D here) vs
  obtain ⟨us,eq⟩ := first_last js D (D/((m+1:Nat):Rat)) (m+1)
  obtain ⟨l,r,pair,left,right⟩ := first_rise f us (Rat.not_le.mp low) hi
  rw [← eq] at pair
  have bounds := local_gap here pair
  exact ⟨l,r,pair,bounds.low,bounds.order,left,right⟩

end Orienteering.Discount.Carve.Band.Boundary
