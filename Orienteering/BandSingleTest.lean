import Orienteering.BandSingle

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

variable {goal : Rat}

/-- A lower bound independent of the computed flow or its prices.
The first alternative is the cost already paid from reward surplus
or growth time. In the second, each of four distances must be large. -/
def Threshold (J : Instance V) (x y u v : V) (d bill : Rat) :=
  d/8 < bill ∨ ∀ i, i = x ∨ i = y → ∀ j, j = u ∨ j = v →
      13*d < 8*bill + 16*J.d i j

private theorem near {d b h : Rat} (le : d/8 ≤ h) (gt : h < b + 2*0) : d/8 < b := by grind

private theorem far {d b h c : Rat} (le : d/8 + 3*((d-0)/2) ≤ h)
    (gt : h < b+2*c) : 13*d < 8*b+16*c := by
  have := Rat.div_mul_cancel (a:=d-0) (b:=2) (by decide)
  have := Rat.div_mul_cancel (a:=d) (b:=8) (by decide)
  grind

theorem threshold (pair : Paired (requests x y [(u,v)]) ts)
    (extra : Transport.span I [(u,v)]/8 + 3*(apartSpan I J x y [(u,v)] (arcs ts)/2) ≤
        remaining I a x y [(u,v)] (arcs ts))
    (test : ∀ vs c, Covers J (mark x y x y (requests x y [(u,v)])) (arcs ts) vs →
      TreeCost J (mark x y x y (requests x y [(u,v)])) vs c →
      remaining I a x y [(u,v)] (arcs ts) < g + 2*c) :
    Threshold J x y u v (I.d u v) g := by
  by_cases eq : (seed J (arcs ts)).name v = (seed J (arcs ts)).name x
  · left
    have le := remaining_ge I J a x y [(u,v)] (arcs ts) extra
    rw [singleton_span] at le
    exact near le (test _ 0 (pair_only J pair eq) (.start _ (mark_start ..)))
  right
  intro i hi j hj
  obtain ⟨cover,tree⟩ := pair_cover J pair hi hj
  unfold apartSpan at extra
  rw [pair_outside J pair eq,singleton_span,show Transport.span I [] = 0 from rfl] at extra
  exact far extra (test _ _ cover tree)

def SingleTest (I J : Instance V) (x y u v : V) (M : V → Bool) (m : Nat) (goal : Rat) :=
  let ds := requests x y [(u,v)]
  let B := mark x y x y ds
  let Z := zoneOf M B
  let f := level J B x Z ds (m+1)
  ∀ r ∈ rates J B x m,
    let fs := (Growth.run J B r).periods
    let H := arcs (solve J x B r Z ds (m+1))
    (goal ≤ f r → ∀ l, l = r ∨ Consecutive (rates J B x m) l r →
        Threshold J x y u v (I.d u v) (4*l*(f r-goal))) ∧
    (f r < goal → ∀ rule ∈ rules H fs, goal ≤ value J (larger J H fs rule) →
        Threshold J x y u v (I.d u v) (4*time fs))

theorem Necessary.single (p : Necessary I J a x y M [(u,v)] m goal) :
    SingleTest I J x y u v M m goal := by
  unfold SingleTest
  intro ds B Z f r mem fs H
  obtain ⟨pair,extra,_⟩ := p r mem
  have checks := (p.distance r mem).2.2
  constructor
  · intro high l choice
    exact threshold pair extra (fun vs c cover tree => (checks vs c cover tree).1 high l choice)
  intro low rule mr high
  exact threshold pair extra (fun vs c cover tree => (checks vs c cover tree).2 low rule mr high)

private theorem zero_gap {d c : Rat} (nn : 0 ≤ d) (eq : d/8 < 4*0*c) : False := by
  have := Rat.div_mul_cancel (a:=d) (b:=8) (by decide)
  grind

theorem SingleTest.zero (p : SingleTest I J x y u v M m goal) :
    let ds := requests x y [(u,v)]
    let B := mark x y x y ds
    let Z := zoneOf M B
    goal ≤ level J B x Z ds (m+1) 0 →
    ∀ i, i = x ∨ i = y → ∀ j, j = u ∨ j = v → 13*I.d u v < 16*J.d i j := by
  intro ds B Z high
  rcases (p 0 (.head _)).1 high 0 (.inl rfl) with small|large
  · exact False.elim (zero_gap (I.nonneg _ _) small)
  simpa only [Rat.mul_zero,Rat.zero_mul,Rat.zero_add] using large

end Whole

end Orienteering.Discount.Carve.Band.Boundary
