import Orienteering.BandReturnBound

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
private theorem zero_bill {u b v k h f r w s e g : Rat}
    (priced : v+s ≤ u) (flow : h-r ≤ f+e)
    (discount : f+2*u+r ≤ b+2*w+2*k) (err : e ≤ g) :
    h+2*(v+s-w-k) ≤ b+g := by grind


private theorem remove_factor {b t : Rat} (le : 2*(b-0)+0 ≤ 2*t) : b ≤ t := by grind

/-- The quota of the unaugmented demand may be compared with the
two-vertex walk, even if its single step is too long for a strip. -/
theorem endpoint_line (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ r, 0 ≤ r →
      Covers J B (rowArcs J x B M ds m r) [x] ∧
      I.d x y ≤ total (metric I) (rowArcs J x B M ds m r) ∧
      line J x y B M ds m r [x] (reward I x y []) ≤ I.d x y + beta R/8 := by
  intro M J ds B m r pos
  have nn := (beta_small rp).1
  have keep := on_disk nd (Rat.le_of_lt rp) sm lim
  have all : ∀ z ∈ route x y [], M z := by
    intro z mz
    apply keep
    simp [route] at mz ⊢
    grind
  let Z := zoneOf M B
  have fixed : B x := mark_start ..
  have legal : Z.Legal (steps x y []) := channel_steps all
  have sz : (steps x y []).length ≤ J.vertices.length :=
    List.length_pos_of_mem (J.complete x)
  have sel : Selection I x R (route x y []) [] :=
    ⟨by simp,by simp,.nil⟩
  have sub : Pieces x y [] (steps x y []) := .base (trail_steps ..)
  obtain ⟨pair,_,pay,_⟩ := constrained sub sz legal fixed pos (cap_bound J x) (Nat.succ_pos m)
  have rep : Covers J B (rowArcs J x B M ds m r) [x] := cover_roots J pair
  refine ⟨rep,?_,?_⟩
  · have z := pair.reversal I x R (by simp) .nil (by simp)
    rw [I.diag] at z
    change 2*(I.d x y - 0) + 0 ≤ 2*total (metric I) (rowArcs J x B M ds m r) at z
    exact remove_factor z
  have hist := (record J B pos).1
  obtain ⟨rows,lg⟩ := hist.ledger
  change _ ≤ length I x y [] + _
  rw [← focused_length I x x y [] all,← focused_reward I x y [] all]
  exact zero_bill (all_price hist lg (includes sel)) pay (source_price hist rep [])
    (error I nn fixed pos Z ds)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
