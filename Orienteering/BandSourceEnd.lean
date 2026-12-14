import Orienteering.BandSourceTests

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

private theorem below {b c d : Rat} (h : b ≤ c) (g : c < d) : b < d := by grind

private theorem connected_bound {gain excess C T : Rat}
    (charged : gain/8 < excess + 4*(C-T)) (paid : excess ≤ gain/8)
    (eq : C = T) : False := by grind

/-- If a row covers the quota with little surplus, a deficit
requires a source component separate from the start. -/
theorem Necessary.disconnected (p : Necessary I J a x y M qs m goal) :
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let f := level J B x Z ds (m+1)
    ∀ r ∈ rates J B x m, goal ≤ f r →
      ∀ l, l = r ∨ Consecutive (rates J B x m) l r →
      4*l*(f r-goal) ≤ Transport.span I qs/8 →
      let H := arcs (solve J x B r Z ds (m+1))
      ∃ z ∈ ds.map Prod.fst, (seed J H).name z ≠ (seed J H).name x := by
  intro ds B Z f r mem high l choice paid H
  obtain ⟨pair,extra,check⟩ := p r mem
  have charged := below (remaining_ge I J a x y qs H extra)
    ((check _ (cover_roots J pair)).1 high l choice)
  have hist := (record J B (nonneg_rates J B x mem)).1
  apply Classical.byContradiction
  intro none
  have conn : ∀ z ∈ ds.map Prod.fst, (seed J H).name z = (seed J H).name x :=
    fun z mz => Classical.byContradiction fun neq => none ⟨z,mz,neq⟩
  apply connected_bound charged paid
  change sources J H (Growth.run J B r).periods (requests x y qs) = _
  unfold sources
  rw [one_component (x:=x) (y:=y) (qs:=qs) J H conn]
  exact singleton_price hist (mark_start ..)

theorem Necessary.zero (p : Necessary I J a x y M qs m goal) (nn : 0 ≤ Transport.span I qs) :
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    goal ≤ level J B x Z ds (m+1) 0 →
      let H := arcs (solve J x B 0 Z ds (m+1))
      ∃ z ∈ ds.map Prod.fst, (seed J H).name z ≠ (seed J H).name x := by
  intro ds B Z high
  apply p.disconnected 0 (.head _) high 0 (.inl rfl)
  rw [Rat.mul_zero, Rat.zero_mul]
  have := Rat.div_mul_cancel (a:=Transport.span I qs) (b:=8) (by decide)
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
