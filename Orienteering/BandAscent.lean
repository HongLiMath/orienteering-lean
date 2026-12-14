import Orienteering.BandPick
import Orienteering.VirtualAscent

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V}
    {A : V → Bool} {W lam r : Rat} {L F : Gap.Slot V → Rat} {anchors : List V}
    {rows : V → List (Atom V)} {fs : List (Frame V)} {s : Growth.State V}

open Growth.Completion.Virtual
variable {H' : Pairs V}

def upViews (J : Instance V) (b : Growth.Completion.Plan V) (fs : List (Frame V))
    (s : Growth.State V) (H' : Pairs V) :=
  let vs := promoted J b.H H' fs
  Wood.views vs (Wood.plan J (finish J b.H fs) (blockList J fs s) (rules b.H fs) vs)

theorem up_count (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x) (p' : Insert J A b.H H' u v) :
    (upViews J b fs s H').length ≤ J.vertices.length := by
  have ord := (p'.promote hist fixed span).2
  unfold upViews
  rw [Wood.views_size]
  exact ord.length J

private theorem interpolate {d s c x y f a b : Rat}
    (h : d ≤ s + 4*c*(x - a) + f + 4*(b*0))
    (lt : x < y) (nn : 0 ≤ c) : d ≤ s + 4*c*(y - a) + f := by
  have le := Rat.mul_le_mul_of_nonneg_left
    (show x-a ≤ y-a by grind) (show 0 ≤ 4*c from Rat.mul_nonneg (by decide) nn)
  rw [Rat.mul_zero,Rat.mul_zero,Rat.add_zero] at h
  grind

/-- Every intermediate real-valued quota is covered by a single
stage, even when the two adjacent rewards differ by an arbitrary amount. -/
theorem ascend_at (pos : 0 ≤ lam) (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x)
    (l : Ledger J A lam fs s rows) (paths : Anchored J A b.H anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y xs) (p' : Insert J A b.H H' u v)
    (lo : value J (Growth.Completion.keep J b.H fs) < r)
    (hi : r ≤ value J (promoted J b.H H' fs)) :
    ∃ z ∈ upViews J b fs s H', r ≤ value J z.1 ∧
      (∀ ⦃v⦄, A v = true → v ∈ z.1) ∧
      Gap.Spans (finish J b.H fs).graph z.1 (b.H ++ real J b.H fs z.1) ∧
      2*Growth.cost J (real J b.H fs z.1) + 4*prices fs (unit b.H anchors) ≤
      2*length J b.x b.y xs + 4*lam*(r - reward J b.x b.y xs) +
        surcharge J rows fs b.x b.y xs := by
  obtain ⟨cut,ord⟩ := p'.promote hist fixed span
  rw [Strip.same_value] at lo hi
  obtain ⟨⟨U,v⟩,mem,high,low⟩ := cross_trace ord.trace lo hi
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨ys,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  obtain ⟨mid,S,pt⟩ := Growth.Completion.during hist b.H span cut ord mem
  refine ⟨(ys,w),m,?_,mid.pins,⟨mid.pres _ (tree hist b.H span).spanning,
    fun _ a _ c e => Window.all_edges a c e⟩,?_⟩
  · rw [Strip.same_value]; exact high
  have alloc := guarded_allocation _ b.H (l.allocation hist (X := vertices b.x b.y xs) incl)
  have bill := marked_comparison hist l mid fixed span paths b.y xs alloc cut pt
  change rewardSet J (rest (members ys) (one w)) < r at low
  exact interpolate bill low pos

def upMenu (J : Instance V) (b : Growth.Completion.Plan V) (fs : List (Frame V))
    (s : Growth.State V) (H' : Pairs V) :=
  (upViews J b fs s H').map fun z => b.choose J z.1 (real J b.H fs z.1)

theorem upMenu_count (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x) (p' : Insert J A b.H H' u v) :
    (upMenu J b fs s H').length ≤ J.vertices.length := by
  rw [upMenu,List.length_map]
  exact up_count hist fixed span p'

private theorem add_cost {w d u k a b s f : Rat}
    (h : w+d ≤ 2*u + f) (g : 2*u + k ≤ a + b + s) :
    w+d ≤ a + b + s + f - k := by grind

theorem up_pick (pos : 0 ≤ lam) (hist : History J A lam fs s)
    (suit : Priced J A b t (W + adjustment b J p) L F)
    (span : ∀ u, s.rep u = s.rep b.x)
    (l : Ledger J A lam fs s rows) (paths : Anchored J A b.H anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y xs) (p' : Insert J A b.H H' u v)
    (lo : value J (Growth.Completion.keep J b.H fs) < r)
    (hi : r ≤ value J (promoted J b.H H' fs)) :
    ∃ w ∈ upMenu J b fs s H', r ≤ reward J b.x b.y w ∧
      length J b.x b.y w + (p b.y - p b.x) ≤
        2*length J b.x b.y xs + 4*lam*(r - reward J b.x b.y xs) +
          surcharge J rows fs b.x b.y xs + b.change J W L F -
          4*prices fs (unit b.H anchors) := by
  obtain ⟨z,m,re,pins,conn,bill⟩ :=
    ascend_at pos hist suit.fixed span l paths incl p' lo hi
  obtain ⟨credit,cost⟩ := actual_price suit pins conn
  refine ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,?_,add_cost cost bill⟩
  unfold members at credit
  rw [Strip.same_value,← credit] at re
  exact Rat.le_trans re (b.valid J _ _)

end Orienteering.Discount.Carve.Band.Boundary
