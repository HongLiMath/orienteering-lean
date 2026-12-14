import Orienteering.PriceRefine

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

def locate (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) :
    Nat → Result Range
  | 0 => ⟨w,2⟩
  | k+1 =>
    let a := locate I A t e w k
    let b := stepAt I A t e a.out k
    ⟨b.out,a.work+b.work+3⟩

theorem locate_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (k : Nat) :
    (locate I A t e w k).out = search I A t (ask I A t e) w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [locate,search,stepAt_eq,ih]

theorem locate_le (pos : 0 ≤ w.low) (ok : Brackets (ask I A t e) w)
    (cap : k ≤ 3*I.vertices.length) :
    (locate I A t e w k).work ≤ k*(stepCost I.vertices.length+3)+2 := by
  induction k with
  | zero => simp [locate]
  | succ k ih =>
    obtain ⟨valid,inside,_⟩ := search_spec I A t ok k
    have prev := Nat.le_of_succ_le cap
    have next := stepAt_le (Rat.le_trans pos inside.1) valid prev
    specialize ih prev
    simp only [locate,locate_eq,Nat.succ_mul]
    omega

def changeAt (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (h : Rat) : Result Rat :=
  let p := query I A t e 0
  let q := query I A t e h
  if p.out || !q.out then ⟨0,p.work+q.work+7⟩ else
    let b := locate I A t e ⟨0,h⟩ (3*I.vertices.length)
    let z := query I A t e (firstPoint b.out)
    ⟨if z.out then b.out.low else b.out.high,p.work+q.work+b.work+z.work+16⟩

def changeCost (n : Nat) :=
  queryCost n+queryCost n+(3*n*(stepCost n+3)+2)+queryCost n+16

theorem changeAt_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (h : Rat) :
    (changeAt I A t e h).out = switch I A t e h := by
  simp only [changeAt,query_eq,locate_eq,switch]
  split <;> rfl

theorem changeAt_le (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (pos : 0 ≤ h) :
    (changeAt I A t e h).work ≤ changeCost I.vertices.length := by
  have a := query_le I A t e (Rat.le_refl (a := 0))
  have b := query_le I A t e pos
  simp only [changeAt,query_eq,changeCost]
  split
  · dsimp only; omega
  next no =>
    simp at no
    have ok : Brackets (ask I A t e) ⟨0,h⟩ := by
      refine ⟨?_,no.1,no.2⟩
      have dif : (0 : Rat) ≠ h := by intro eq; rw [← eq] at no; grind
      exact Rat.lt_of_le_of_ne pos dif
    have z : (0 : Rat) ≤ (Range.mk 0 h).low := Rat.le_refl
    have cost := locate_le z ok (Nat.le_refl (3*I.vertices.length))
    obtain ⟨valid,inside,_⟩ := search_spec I A t ok (3*I.vertices.length)
    have lp := Rat.le_trans (Rat.le_trans z inside.1) (Rat.le_of_lt (interior valid.lt).1.1)
    have final := query_le I A t e lp
    simp only [locate_eq]
    omega

theorem changeCost_poly : Poly changeCost := by
  have p := (((constant 3).times input).times (stepCost_poly.plus (constant 3))).plus (constant 2)
  exact (((queryCost_poly.plus queryCost_poly).plus p).plus queryCost_poly).plus (constant 16)

end Orienteering.Growth.Param.PriceGrid
