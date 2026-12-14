import Orienteering.BandSpliceBill
import Orienteering.BandTrial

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

def rowArcs (J : Instance V) (x : V) (B : V → Bool) (M : V → Bool)
    (ds : Pairs V) (m : Nat) (l : Rat) :=
  arcs (solve J x B l (zoneOf M B) ds (m+1))

def changes (J : Instance V) (x y : V) (B : V → Bool) (M : V → Bool)
    (ds : Pairs V) (m : Nat) (l r : Rat) (u : V) :=
  let H := rowArcs J x B M ds m l
  let H' := rowArcs J x B M ds m r
  loop H u (order J x y B H H' r)

theorem appears (sel : Selection I a R (route x y xs) qs)
    (all : ∀ z ∈ route x y xs, disk I x (beta R) z)
    (count : qs.length ≤ extra/2+1) (sc : Scales (extra+3) (variationFactor q) E) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    Consecutive (rates J B x m) l r → B u →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ w ∈ step J x y B l p.1 p.2,
      tidy x y (w.map (retract x M)) ∈ trial sc I a R x y := by
  intro M J ds B m pair pin p mp w mw
  refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨_,?_,rfl⟩))))
  refine List.mem_flatMap.mpr ⟨ds,(Band.listed I x y count).2,?_⟩
  unfold series
  dsimp only
  rw [if_pos (legal_ds sel all B)]
  refine List.mem_flatMap.mpr ⟨(l,r),neighbor_pair.mpr pair,?_⟩
  refine List.mem_map.mpr ⟨w,?_,rfl⟩
  refine List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨I.complete u,pin⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨p,mp,mw⟩

private theorem map_cost {x y d s k t e p r : Rat}
    (le : x ≤ y) (bill : y+d ≤ 2*s+4*k*(r-r)+4*t+2*e+p)
    {f : Rat} (fee : e ≤ f) : x+d ≤ 2*s+4*t+2*f+p := by grind

/-- At a crossing of the actual grid there is a single candidate in the
program with the full comparison reward and this length bound. -/
theorem interpolate (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    f l < reward I x y xs → reward I x y xs ≤ f r →
    let H := rowArcs J x B M ds m l
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs, Covers J B H vs →
    ∃ p ∈ changes J x y B M ds m l r u, ∃ w ∈ trial sc I a R x y,
      reward I x y xs ≤ reward I x y w ∧
      length I x y w + total (metric I) H ≤ 2*length I x y xs +
        4*prices fs (met (members vs))+2*(beta R/8)+
        (charge J fs vs p.1 - charge J fs vs H) := by
  intro M J ds B m f l r pair low high H fs u pin vs rep
  have nn := (beta_small rp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  let Z := zoneOf M B
  let G := rowArcs J x B M ds m r
  have fixedX : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have up := nonneg_rates J B x (ends pair).2
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨left,ok,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixedX lp (cap_bound J x) (Nat.succ_pos m)
  have right := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixedX up (cap_bound J x) (Nat.succ_pos m)).1
  have hi : reward I x y xs ≤ reward J x y (rightWalk J x y B G r) :=
    Rat.le_trans high (right_prize sel right up J)
  obtain ⟨p,mp,w,mw,re,bill⟩ := price (r:=r) (H':=G) sel all left rep pin lp _ _ ok pay low hi
  have err := error I nn fixedX lp Z ds
  have mem := appears sel all count sc pair pin p mp w mw
  exact ⟨p,mp,_,mem,Rat.le_trans re (tidy_reward I x y _),
    map_cost (shortcut_length I x y (tidy_sublist x y _)) bill err⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
