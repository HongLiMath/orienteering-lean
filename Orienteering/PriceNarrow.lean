import Orienteering.PriceQuery

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

/-- There is no test at a negative intercept. Even a root computed by
extrapolation is first compared with both ends of the current range. -/
def trimAt (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (x : Rat) :
    Result Range :=
  if In w x then
    let a := query I A t e x
    ⟨if a.out then ⟨w.low,x⟩ else ⟨x,w.high⟩,a.work+9⟩
  else ⟨w,5⟩

theorem trimAt_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (x : Rat) :
    (trimAt I A t e w x).out = trim (ask I A t e) w x := by
  unfold trimAt trim
  split <;> simp only [query_eq]

theorem trimAt_le (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V)
    (pos : 0 ≤ w.low) (x : Rat) :
    (trimAt I A t e w x).work ≤ queryCost I.vertices.length+9 := by
  unfold trimAt
  split
  next ok => exact Nat.add_le_add_right (query_le I A t e (Rat.le_trans pos (Rat.le_of_lt ok.1))) _
  dsimp only
  omega

def scan (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) :
    List Rat → Result Range
  | [] => ⟨w,2⟩
  | x::xs =>
    let p := trimAt I A t e w x
    let b := scan I A t e p.out xs
    ⟨b.out,p.work+3+b.work⟩

theorem scan_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (xs : List Rat) :
    (scan I A t e w xs).out = narrow (ask I A t e) w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp only [scan,narrow,trimAt_eq,ih]

theorem scan_le (pos : 0 ≤ w.low) (h : Brackets (ask I A t e) w) (xs : List Rat) :
    (scan I A t e w xs).work ≤ xs.length*(queryCost I.vertices.length+12)+2 := by
  induction xs generalizing w with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨valid,inside,_⟩ := trim_spec h x
    have tail := ih (Rat.le_trans pos inside.1) valid
    have head := trimAt_le I A t e pos x
    simp only [scan,trimAt_eq,List.length_cons,Nat.succ_mul]
    omega

end Orienteering.Growth.Param.PriceGrid
