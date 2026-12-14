import Orienteering.BinaryMarkRegion

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}

/-- The list of fixed vertices includes the interval endpoints.
Only the marked vertices are excluded from the discount computation. -/
structure Input (V : Type) where
  table : Tables V
  center : V
  width : Fraction
  radius : Fraction
  price : Fraction
  pins : List V
  fixed : List V

structure Ready (k b : Nat) (z : Input V) (I : Instance V) (d : Landmark.Settings V) : Prop where
  data : Data k z.table I 0
  geom : ∃ R, Holds k z.width R ∧ area I z.center R z.pins = d.zone
  radius : Holds k z.radius d.radius
  price : Holds b z.price d.price
  fixed : Forest.Flags k z.fixed d.fixed
  pins : z.pins.length ≤ k
  count : d.count = I.vertices.length+1
  rate : d.precision = Landmark.rate I.vertices.length
  nonneg : 0 ≤ d.price

def setup (T : Tables V) (x y u : V) (pins : List V) (p q a : Fraction) :=
  Input.mk T u p q a pins (x::y::pins)

theorem setup_spec (h : Data k T I 0) (s : Holds k p R) (r : Holds k q (Accuracy.extent I R))
    (t : Holds b a lam) (pos : 0 ≤ lam) (x y u : V) (l : pins.length+2 ≤ k) :
    Ready k b (setup T x y u pins p q a) I
      (Landmark.setting I (Landmark.base I (terminals x y) lam u R) u R pins) := by
  refine ⟨h,⟨R,s,rfl⟩,r,t,?_,by change pins.length ≤ k;omega,rfl,rfl,pos⟩
  constructor
  · simp only [setup,List.length_cons];omega
  intro z
  simp [setup,Landmark.setting,Landmark.mark,Landmark.localize,Landmark.base,terminals,or_assoc]

def trial (z : Input V) (k b : Nat) (H : List (V × V)) (e : V × V) :=
  let n := z.table.vertices.length
  let r := region z.table k z.center z.width z.pins H
  let y := Flow.zone z.table k b k 1 (n+1) (Landmark.rate n) z.fixed r.out z.price z.radius [e]
  (⟨Discount.arcs y.out.paths,r.work+y.work+32*(n+1)*(n+1)⟩ : Eval _)

def trialCost (k b n m : Nat) :=
  regionCost k m+Flow.zoneCostBound k b k n 1 (n+1) (Landmark.rate n)+32*(n+1)*(n+1)

theorem trial_spec {z₀ : Input V} (h : Ready k b z₀ I d) (s : H.length ≤ m) (e : V × V) :
    let n := I.vertices.length
    let f := trial z₀ k b H e
    f.out = Landmark.trial I d H e ∧ f.work ≤ trialCost k b n m ∧
      (Landmark.trial I d H e).length ≤ n := by
  obtain ⟨R,a,t⟩ := h.geom
  obtain ⟨y,u⟩ := region_spec h.data a z₀.center h.pins s
  rw [t] at y
  obtain ⟨w,f⟩ := Flow.zone_spec h.data y h.radius h.fixed h.price h.nonneg
    (show [e].length ≤ 1 from Nat.le_refl _) (Nat.le_succ _) (Landmark.rate I.vertices.length)
  refine ⟨?_,?_,Evaluation.trial_size I d H e⟩
  · simp only [trial,h.data.vertices,Landmark.trial,h.count,h.rate,w.2]
  · simp only [trial,h.data.vertices]
    exact Nat.add_le_add_right (Nat.add_le_add u f) _

end Marks

end Orienteering.Binary
