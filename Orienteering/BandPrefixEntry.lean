import Orienteering.BandPrefixMenu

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

theorem row_mem (I : Instance V) (R : Rat) (x y : V) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ r ∈ rates J B x m,
      (f r,4*r*(f r-reward I x y [])) ∈ menu I R x y := by
  intro M J ds B m f r mem
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r,mem,rfl⟩))

theorem view_mem (I : Instance V) (R : Rat) (x y : V) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ p ∈ loop H u front, ∀ d ∈ views J x y B l p.1 p.2,
      (value J d.1,leafFee I J x y u l front d) ∈ menu I R x y := by
  intro M J ds B m l r pair H G u pin front back eq p mp d md
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(l,r),neighbor_pair.mpr pair,?_⟩))
  refine List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨I.complete u,pin⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨front,parts_spec.mpr ⟨back,eq⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨p,mp,List.mem_map.mpr ⟨d,md,rfl⟩⟩

theorem realize (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (mem : entry ∈ menu I R x y) :
    ∃ w ∈ trial sc I a R x y, entry.1 ≤ reward I x y w ∧
      length I x y w ≤ I.d x y+2*(beta R/8)+entry.2 := by
  rcases List.mem_append.mp mem with base|join
  · obtain ⟨r,m,rfl⟩ := List.mem_map.mp base
    obtain ⟨w,mw,re,cost⟩ := unaugmented sc rp nd sm lim r m
    have shift {i j u v : Rat} (h : i ≤ j+u+v) : i ≤ j+v+u := by grind
    exact ⟨w,mw,re,shift cost⟩
  obtain ⟨⟨l,r⟩,m,t⟩ := List.mem_flatMap.mp join
  obtain ⟨u,mu,j⟩ := List.mem_flatMap.mp t
  obtain ⟨front,mf,k⟩ := List.mem_flatMap.mp j
  obtain ⟨back,eq⟩ := parts_spec.mp mf
  obtain ⟨p,mp,n⟩ := List.mem_flatMap.mp k
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp n
  obtain ⟨w,mw,gain,_,le⟩ := single_view sc rp nd sm lim l r (neighbor_pair.mp m) u (List.mem_filter.mp mu).2
    front back eq p mp d md
  exact ⟨w,mw,gain,le⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
