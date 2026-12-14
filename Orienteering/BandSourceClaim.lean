import Orienteering.BandSourceRoots

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Classical

omit [DecidableEq V] in
theorem source_or_unit (ds : List V) (ts : List (Trip V)) (b : Discount.Block V)
    (visit : touches b (arcs ts) ∨ hits (members ds) (accepts b.mask)) :
    1 ≤ met (members ds) (accepts b.mask) +
      unit (arcs ts) ds (accepts b.mask) := by
  rw [Landmark.touch_iff] at visit
  unfold met unit Completion.credit
  split <;> split <;> grind

theorem on_mark (J : Instance V) (pair : Paired (requests x y qs) ts)
    (pin : mark x y x y (requests x y qs) z) (yes : b.mask z) :
    1 ≤ met (members (roots J (arcs ts) ((requests x y qs).map Prod.fst))) (accepts b.mask) +
      unit (arcs ts) (roots J (arcs ts) ((requests x y qs).map Prod.fst)) (accepts b.mask) := by
  apply source_or_unit
  rcases terminal_use J pair pin with src|arc
  · exact .inr ⟨z,src,yes⟩
  exact .inl (Landmark.touch_iff.mpr ⟨z,arc,yes⟩)

omit [DecidableEq V] in
theorem twice (nx : ¬ b.mask x) (ny : ¬ b.mask y)
    (hit : hits (vertices x y xs) (accepts b.mask)) :
    Batch.capTwo (Discount.load b (steps x y xs)) = 2 := by
  obtain ⟨z,m,mz⟩ := hit
  have a : ¬ accepts b.mask x := nx
  have c : ¬ accepts b.mask y := ny
  have lower := detour (accepts b.mask) (u:=x) (v:=y) (by grind) m (by grind)
  rw [count_load] at lower
  unfold Batch.capTwo
  split <;> grind

def current (J : Instance V) (M : V → Bool) (x y : V) (ds : List (V × V))
    (b : Discount.Block V) :=
  Batch.acceptsPrice J ⟨zoneOf M (mark x y x y ds),ds⟩ b

theorem eligible_off (ok : current J M x y ds b) :
    ∀ z, b.mask z → ¬ mark x y x y ds z := by
  intro z m
  have blocked := (Zone.accepts_iff.mp ((Bool.and_eq_true _ _).mp ok).1 z m).2.1
  simp only [zoneOf,Bool.not_eq_true'] at blocked
  simp only [blocked,Bool.false_eq_true,not_false_eq_true]

omit [DecidableEq V] in
theorem covered_block (ds : List V) (ts : List (Trip V))
    (x y : V) (xs : List V)
    (nx : ¬ b.mask x) (ny : ¬ b.mask y) :
    2*(met (vertices x y xs) (accepts b.mask)*b.weight) +
      (if touches b (arcs ts) then 2*b.weight else 0) ≤
      2*(met (members ds) (accepts b.mask)*b.weight) +
      2*(unit (arcs ts) ds (accepts b.mask)*b.weight) +
      b.weight * Batch.capTwo (Discount.load b (steps x y xs)) := by
  have first : 2*(met (vertices x y xs) (accepts b.mask)*b.weight) ≤
      b.weight * Batch.capTwo (Discount.load b (steps x y xs)) := by
    unfold met
    split
    · next hit => rw [twice nx ny hit]; grind
    rw [Rat.zero_mul,Rat.mul_zero]
    exact Rat.mul_nonneg b.pos (Batch.cap_nonneg (Batch.load_pos ..))
  have nn := b.pos
  split
  · next visit =>
    have r := Rat.mul_le_mul_of_nonneg_right (source_or_unit ds ts b (.inl visit)) nn
    rw [Rat.add_mul] at r
    grind
  have m : 0 ≤ met (members ds) (accepts b.mask)*b.weight := by
    unfold met; split <;> grind
  have u : 0 ≤ unit (arcs ts) ds (accepts b.mask)*b.weight := by
    unfold unit; split <;> grind
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
