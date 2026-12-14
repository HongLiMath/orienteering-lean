import Orienteering.BandAscent
import Orienteering.BandWholeBill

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

theorem build (J : Instance V) (par : Euler.Parity x y H) (fixed : A x) :
    Setup J (J.d x) x y [] 0 [] H A (J.d x y - J.d x x) := by
  have pat := Gap.Pattern.window (p:=J.d x) par (.nil y)
  rw [Rat.add_zero,List.append_nil] at pat
  refine ⟨?_,rfl,rfl,by simp,fixed,by simp,⟨by simp,by simp,by simp,by simp⟩,
    by simp,?_⟩
  · intro i j; have := J.triangle x i j; grind
  exact pat

theorem parity (par : Euler.Parity x y (es ++ (u,z)::ds)) (v : V) :
    Euler.Parity x y (es ++ (u,v)::(v,z)::ds) := by
  apply Euler.transfer par
  intro w
  rw [total_append,total_append,total,total,total]
  simp only [divergence]
  grind

def step (J : Instance V) (x y : V) (A : V → Bool) (lam : Rat) (H H' : Pairs V) :=
  let g := Growth.run J A lam
  upMenu J (plan J (J.d x) x y [] 0 [] H) g.periods g.last H'

theorem step_size (p' : Insert J A H H' u v) (fixed : A x) (pos : 0 ≤ lam) (y : V) :
    (step J x y A lam H H').length ≤ J.vertices.length :=
  upMenu_count (b:=plan J (J.d x) x y [] 0 [] H) (record J A pos).1 fixed
    (Growth.connected J pos fixed) p'

theorem pick_step (p' : Insert J A H H' u v)
    (par : Euler.Parity x y H) (paths : Anchored J A H anchors)
    (fixed : A x) (incl : ∀ z, A z = true → z ∈ route x y xs)
    (pos : 0 ≤ lam)
    (ledger : Ledger J A lam (Growth.run J A lam).periods (Growth.run J A lam).last rows)
    (lo : value J (Growth.Completion.keep J H (Growth.run J A lam).periods) < r)
    (hi : r ≤ value J (promoted J H H' (Growth.run J A lam).periods)) :
    let fs := (Growth.run J A lam).periods
    ∃ w ∈ step J x y A lam H H', r ≤ reward J x y w ∧
      length J x y w ≤ 2*length J x y xs + 4*lam*(r - reward J x y xs) +
        surcharge J rows fs x y xs + total (metric J) H - 4*prices fs (unit H anchors) := by
  have use := (build J par fixed).install Rat.le_refl
  obtain ⟨w,m,re,le⟩ := up_pick (J:=J) (xs:=xs)
    (b:=plan J (J.d x) x y [] 0 [] H) (p:=J.d x)
    pos (record J A pos).1 use (Growth.connected J pos fixed) ledger paths incl p' lo hi
  intro fs
  refine ⟨w,m,re,?_⟩
  change length J x y w + (J.d x y - J.d x x) ≤
    2*length J x y xs + 4*lam*(r - reward J x y xs) +
      surcharge J rows fs x y xs + (plan J (J.d x) x y [] 0 [] H).change J
        (J.d x y - J.d x x) (feeL x 0) (feeR y 0) - 4*prices fs (unit H anchors) at le
  rw [Whole.change] at le
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
