import Orienteering.BandPrefixUniform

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/-- Every prescribed subset of the right prefix can be kept on the
same walk, together with the old pins. A missing vertex is the one
whose deletion is charged. -/
theorem joint_walk (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ zs, (∀ z ∈ zs, (B z = true ∨ onPath H z) ∨ z ∈ front) →
    (¬ zs ⊆ Growth.Completion.keep J H (Growth.run J B l).periods) →
    ∃ p ∈ loop H u front, ∃ d ∈ views J x y B l p.1 p.2,
      d.2 ∈ zs ∧ d.2 ∈ front ∧ zs ⊆ d.1 ∧
      d.1 ⊆ promoted J p.1 p.2 (Growth.run J B l).periods ∧
      ∃ w ∈ trial sc I a R x y, value J zs ≤ reward I x y w ∧
        (∀ z ∈ zs, M z → z ∈ route x y w) ∧
        length I x y w ≤ I.d x y+2*(beta R/8)+leafFee I J x y u l front d := by
  intro M J ds B m l r pair H G u pin front back eq zs cover gap
  have pos := nonneg_rates J B x (ends pair).1
  obtain ⟨p,mp,d,md,a₁,a₂,sub,small,_⟩ :=
    joint_view J (mark_start x y x y ds) pin y pos H front zs cover gap
  obtain ⟨w,mw,gain,vis,cost⟩ := single_view sc rp nd sm lim l r pair u pin front back eq p mp d md
  exact ⟨p,mp,d,md,a₁,a₂,sub,small,w,mw,
    Rat.le_trans (value_mono J (fun _ m => sub m)) gain,fun z m => vis z (sub m),cost⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
