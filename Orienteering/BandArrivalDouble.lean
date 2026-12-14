import Orienteering.BandArrivalFactor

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
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {ps : List (Pairs V × Pairs V)} {Q : Pairs V × Pairs V → Prop} {N b₀ : Rat}

private theorem double {p a e t b z : Rat} (up : a+e ≤ t)
    (bad : a+b < e) (pos : 0 < p) (tail : p*(t+b) ≤ z) :
    p*2*(a+b) < z := by
  have h := Rat.mul_lt_mul_of_pos_left (show 2*(a+b) < t+b by grind) pos
  rw [Rat.mul_assoc]
  grind

private theorem move {p a t b z : Rat} (up : a ≤ t) (pos : 0 < p)
    (tail : p*(t+b) ≤ z) :
    p*(a+b) ≤ z ∧ (p*(t+b) < z → p*(a+b) < z) := by
  have h := Rat.mul_le_mul_of_nonneg_left (show a+b ≤ t+b by grind) (Rat.le_of_lt pos)
  grind

theorem amplified (hist : History J A l fs s) (seq : Sequence J A F ps)
    (start : pins J A H ⊆ pins J A F) (init : prior J A fs H F ≤ N)
    (cap : ∀ p ∈ ps, prior J A fs H p.2 ≤ N)
    (bad : ∀ p ∈ ps, Q p → prior J A fs H p.1 + b₀ < opening J A fs p) :
    let value := factor Q ps * (prior J A fs H F + b₀)
    value ≤ N+b₀ ∧ ((∃ p ∈ ps, Q p) → value < N+b₀) := by
  induction seq with
  | stop F =>
    have eq : factor Q [] = 1 := rfl
    dsimp only
    rw [eq,Rat.one_mul]
    exact ⟨Rat.add_le_add_right.mpr init,fun ⟨_,m,_⟩ => False.elim (List.not_mem_nil m)⟩
  | @next F G u v ps ins tail ih =>
    have sub : pins J A H ⊆ pins J A G := start.trans (pins_step ins)
    have next := ih sub (cap (F,G) (.head _))
      (fun p m => cap p (.tail _ m)) (fun p m => bad p (.tail _ m))
    dsimp only
    rw [factor_cons]
    split
    · rename_i good
      have strict := double (rises hist ins start) (bad (F,G) (.head _) good)
        (factor_pos Q ps) next.1
      exact ⟨Rat.le_of_lt strict,fun _ => strict⟩
    rename_i skip
    have first := move (monotone hist H ins) (factor_pos Q ps) next.1
    refine ⟨first.1,?_⟩
    rintro ⟨p,m,g⟩
    rcases List.mem_cons.mp m with rfl|mem
    · exact False.elim (skip g)
    exact first.2 (next.2 ⟨_,mem,g⟩)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
