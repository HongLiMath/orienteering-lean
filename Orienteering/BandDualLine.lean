import Orienteering.BandRestoreTotal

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

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

omit [DecidableEq V] in
/-- The all-vertex set is a reference for the ledger. Its order has
no relation to the comparison walk. -/
theorem all_vertices (J : Instance V) (x y v : V) : vertices x y J.vertices v := by
  exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (J.complete v))))

theorem all_price (hist : History J A l fs s) (lg : Ledger J A l fs s rows)
    (inc : ∀ z, A z = true → z ∈ route x y xs) :
    prices fs (met (vertices x y J.vertices)) + l*(reward J x y xs - reward J x y J.vertices) ≤
      prices fs (met (vertices x y xs)) := by
  have alloc := lg.allocation hist (X:=vertices x y xs) inc
  have ub := ordinary_payment (F:=vertices x y J.vertices) alloc
    (fun w => .inl (all_vertices J x y w))
  rw [lg.met_eq (vertices x y xs),lg.met_eq (vertices x y J.vertices),Strip.actual,Strip.actual]
  simp only [Rat.mul_zero,Rat.add_zero] at ub
  grind

/-- An affine lower bound before subtracting the error of the flow.
The anchors and the flow belong to this row alone. -/
noncomputable def line (J : Instance V) (x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (l : Rat) (vs : List V) (q : Rat) :=
  let H := rowArcs J x B M ds m l
  let fs := (Growth.run J B l).periods
  total (metric J) H + 2*(prices fs (met (vertices x y J.vertices)) +
    l*(q-reward J x y J.vertices) - prices fs (met (members vs)) - prices fs (unit H vs))

theorem line_mono (J : Instance V) (x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (lp : 0 ≤ l) (vs : List V) {u v : Rat} (lt : u ≤ v) :
    line J x y B M ds m l vs u ≤ line J x y B M ds m l vs v := by
  unfold line
  have le := Rat.mul_le_mul_of_nonneg_left
    (show u - reward J x y J.vertices ≤ v - reward J x y J.vertices by grind) lp
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
