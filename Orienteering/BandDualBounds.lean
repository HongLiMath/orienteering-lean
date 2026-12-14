import Orienteering.BandDualFloor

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

noncomputable def rightBound (I J : Instance V) (x y : V) (B M : V → Bool)
    (ds : Pairs V) (m : Nat) (r : Rat) (ys : List V) (c : Rat) :=
  let G := rowArcs J x B M ds m r
  let f := level J B x (zoneOf M B) ds (m+1)
  2*line J x y B M ds m r ys (f r)+2*c - total (metric I) G

noncomputable def leftBound (I J : Instance V) (x y : V) (B M : V → Bool)
    (ds : Pairs V) (m : Nat) (l : Rat) (vs : List V) (c : Rat) (z : V)
    (F : Pairs V) (d : List V × V) :=
  let H := rowArcs J x B M ds m l
  let fs := (Growth.run J B l).periods
  2*line J x y B M ds m l vs (lower J d)+2*c+
    (charge J fs vs F-charge J fs vs H) + 2*prices fs (across z d.2) - total (metric I) H

theorem right_bound (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ r ∈ rates J B x m,
    let G := rowArcs J x B M ds m r
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∃ w ∈ trial sc I a R x y, f r ≤ reward I x y w ∧
      length I x y w ≤ rightBound I J x y B M ds m r ys C := by
  intro M J ds B m f r mem G ys rep tree
  obtain ⟨w,mw,re,len⟩ := line_base rp nd sm lim sel count r mem ys rep tree
  have inside : tidy x y w ∈ trial sc I a R x y := List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mw,rfl⟩))))))
  refine ⟨_,inside,Rat.le_trans re (tidy_reward I x y _),?_⟩
  have cut := shortcut_length I x y (tidy_sublist x y w)
  simp only [rightBound,rowArcs]
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
