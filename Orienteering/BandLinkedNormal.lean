import Orienteering.BandLinkedBase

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
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}


variable {φ : Prune.Region V → Rat}

/-- The charge of an ordinary route with a freely chosen connection
for each component. No witness of the connection is input to the algorithm. -/
def ordinaryLink (I J : Instance V) (a x y : V) (B M : V → Bool)
    (ds : Pairs V) (m : Nat) (R saving r c : Rat) : Offer :=
  let f := level J B x (zoneOf M B) ds (m+1) r
  ⟨f,f,2*c+6*(beta R/8)+(I.d a y-I.d a x)+saving-total (metric I) (rowArcs J x B M ds m r)⟩

theorem base_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, r ∈ rates J B x m → (l = r ∨ Consecutive (rates J B x m) l r) →
    ∀ vs, Covers J B (rowArcs J x B M ds m r) vs →
    Pivot.Links J B (rowArcs J x B M ds m r) vs φ c →
    (ordinaryLink I J a x y B M ds m R (targetSaving I a R x y xs) r c).pays l (reward I x y xs) →
    Success sc I a R x y xs := by
  intro M J ds B m l r mem opt vs rep tree ok
  have nn := (beta_small rp).1
  have adj : ∃ η, Adjacent J l r (cap J x) η ∧ (J.vertices.length:Rat)*η ≤ beta R/8 := by
    rcases opt with rfl|pair
    · have := Rat.div_mul_cancel (a:=beta R) (b:=8) (by decide)
      exact ⟨0,⟨Rat.le_refl,Rat.le_refl,fun z => by rw [Rat.add_zero]; exact Rat.le_refl⟩,
        by rw [Rat.mul_zero]; grind⟩
    exact ⟨_,adjacent J B x m pair,grid I x nn⟩
  obtain ⟨η,near,small⟩ := adj
  obtain ⟨w,mw,re,len⟩ := linked_base rp nd sm lim sel count r mem l η near small vs rep tree
  have inside : tidy x y w ∈ trial sc I a R x y := List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mw,rfl⟩))))))
  refine ⟨_,inside,afford rp ?_,Rat.le_trans ok.1 (Rat.le_trans re (tidy_reward I x y _))⟩
  have cut := shortcut_length I x y (tidy_sublist x y w)
  have fee := ok.2
  simp only [ordinaryLink,rowArcs] at fee
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
