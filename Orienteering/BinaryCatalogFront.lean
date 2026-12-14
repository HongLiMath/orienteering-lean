import Orienteering.BinaryCatalogBoundary

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}
variable {lo hi : Strip.State V} {w₀ : Nat} {D : List V}

def which (T : Tables V) (k b : Nat) (orig u v : V) (q a : Fraction) (D xs : List V) (z : V) :=
  let s := boundary T k (frontWidth k) orig u q a D z
  let t := boundary T k (frontWidth k) orig v q a D z
  let m := middle T k orig u v a z
  let f := inList b xs z
  let y := inList b xs u
  let r := onLeft T k orig u v z
  (⟨if (s.out && t.out) && m.out then decide (f.out = y.out) else r.out,
     s.work+t.work+m.work+f.work+y.work+r.work+12⟩ : Eval _)

def whichCost (k b m : Nat) :=
  let t := endCost k (frontWidth k) m
  t+t+middleCost k+findCost b+findCost b+leftCost k+12

theorem which_spec (d : Data k T I B) (bp : Holds k q β) (rp : Holds k a ρ)
    (s : D.length ≤ m) (f : Forest.Flags b xs φ) (orig u v : V) :
    Checks (whichCost k b m) (which T k b orig u v q a D xs)
      (fun z=> if (atEnd I orig u β ρ D z && atEnd I orig v β ρ D z) &&
                    atMidpoint I orig u v ρ z then decide (φ z = φ u)
                  else decide (2*I.d orig z ≤ I.d orig u+I.d orig v)) := by
  intro z
  have l : Geometry.bandWidth k ≤ frontWidth k := Nat.le_add_left ..
  obtain ⟨e₁,t₁⟩ := at_end d bp rp l s orig u z
  obtain ⟨e₂,t₂⟩ := at_end d bp rp l s orig v z
  obtain ⟨e₃,t₃⟩ := middle_spec d rp orig u v z
  constructor
  · simp only [which,e₁,e₂,e₃,inList_eq,Flow.flag_bit f,d.left_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) (inList_work z f.len)) (inList_work u f.len))
    (d.left_work ..)) _

def front (T : Tables V) (k b : Nat) (orig u v : V) (q a : Fraction) (D xs : List V) :=
  let r := Geometry.choose (which T k b orig u v q a D xs) T.vertices
  (⟨Port.mk v r.out,r.work+4⟩ : Eval _)

def frontCost (k b m : Nat) := Geometry.chooseCost k (whichCost k b m)+4

theorem front_spec (d : Data k T I B) (bp : Holds k q β) (rp : Holds k a ρ)
    (s : D.length ≤ m) (f : Forest.Flags b xs φ) (orig u v : V) :
    (front T k b orig u v q a D xs).out = Port.mk v (adjustedFront I orig u v β ρ D φ) ∧
    (front T k b orig u v q a D xs).work ≤ frontCost k b m := by
  have e := Geometry.choose_spec (which_spec d bp rp s f orig u v) d.size
  simp only [front,d.vertices]
  exact ⟨congrArg (Port.mk v) e.1,Nat.add_le_add_right e.2 _⟩

end Catalog

end Orienteering.Binary
