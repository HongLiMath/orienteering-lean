import Orienteering.BinaryReadJournal

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

def readDist (T : Tables V) (k : Nat) (x y : V) :=
  let v := lookup k (x,y) T.dist
  let z := unpack k v.out
  (⟨z.out,v.work+z.work+4⟩ : Eval _)

def readPrize (T : Tables V) (k : Nat) (x : V) :=
  let v := lookup k x T.prize
  let z := unpack k v.out
  (⟨z.out,v.work+z.work+4⟩ : Eval _)

def accessCost (k : Nat) := readCost k+unpackCost k+4

theorem dist_eq (u : Data k T I B) (x y : V) :
    (readDist T k x y).out = I.d x y ∧ (readDist T k x y).work ≤ accessCost k :=
  ⟨unpack_eq (u.dist_holds x y),Nat.add_le_add_right (Nat.add_le_add (u.dist_work ..)
    (unpack_work ..)) _⟩

theorem prize_eq (u : Data k T I B) (x : V) :
    (readPrize T k x).out = I.w x ∧ (readPrize T k x).work ≤ accessCost k := by
  have l : (lookup k x T.prize).work ≤ readCost k :=
    Nat.le_trans (lookup_work ..) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_trans u.prize_len (Nat.le_add_left ..))) _)
  exact ⟨unpack_eq ⟨u.prize x,u.raw.prize x⟩,
    Nat.add_le_add_right (Nat.add_le_add l (unpack_work ..)) _⟩

/-- The witness is a proposition, used only for the metric laws.
The vertex list and both accessors read the given binary tables. -/
def instanceOf (T : Tables V) (k : Nat) (h : ∃ I B, Data k T I B) : Instance V where
  vertices := T.vertices
  once := by obtain ⟨I,B,u⟩ := h; rw [u.vertices]; exact I.once
  complete := by obtain ⟨I,B,u⟩ := h; rw [u.vertices]; exact I.complete
  d x y := (readDist T k x y).out
  diag := by obtain ⟨I,B,u⟩ := h; intro x; rw [(dist_eq u _ _).1]; exact I.diag x
  symm := by obtain ⟨I,B,u⟩ := h; intro x y; rw [(dist_eq u _ _).1,(dist_eq u _ _).1]; exact I.symm x y
  nonneg := by obtain ⟨I,B,u⟩ := h; intro x y; rw [(dist_eq u _ _).1]; exact I.nonneg x y
  triangle := by
    obtain ⟨I,B,u⟩ := h
    intro x y z
    rw [(dist_eq u _ _).1,(dist_eq u _ _).1,(dist_eq u _ _).1]
    exact I.triangle x y z
  w x := (readPrize T k x).out
  positive := by obtain ⟨I,B,u⟩ := h; intro x; rw [(prize_eq u x).1]; exact I.positive x

theorem instance_eq (d : Data k T I B) (h : ∃ I B, Data k T I B) :
    instanceOf T k h = I := by
  have e : (fun x y => (readDist T k x y).out) = I.d :=
    funext fun x => funext fun y => (dist_eq d x y).1
  have t : (fun x => (readPrize T k x).out) = I.w := funext fun x => (prize_eq d x).1
  cases I
  simp only [instanceOf] at e t ⊢
  have r := d.vertices
  simp only at r
  cases r
  cases e
  cases t
  rfl
end Mixing

end Orienteering.Binary
