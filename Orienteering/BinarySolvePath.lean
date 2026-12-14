import Orienteering.BinaryPathColumn

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {K : Rat} {ps : Discount.Prices V} {st : Block V × Rat}
variable {cs ds : List (Price V)} {pr : Price V}
open Discount.Recovery (Table)
variable {price : V × V → Eval Fraction} {paths : List (List (V × V))}
    {col : Table V} {target src : V}

def makeColumn (k b n : Nat) (price : V × V → Eval Fraction)
    (vs : List V) (target : V) : Nat → Eval (Table V)
  | 0 => ⟨vs.map (fun v => (v,Discount.direct v target)),vs.length*(2*(k+1)+8)+2⟩
  | i+1 =>
    let a := makeColumn k b n price vs target i
    let v := visit (solveRow k b n price vs a.out) vs
    ⟨v.out,a.work+v.work+6⟩

def columnCost (k b c n i : Nat) :=
  k*(2*(k+1)+8)+2+i*(visitCost k (solveRowCost k b c n)+6)

theorem column_spec (l : I.vertices.length ≤ k) (a : ArcEval b c price g₀)
    (le : i ≤ n) (target : V) :
    let z := makeColumn k b n price I.vertices target i
    Column I g₀ target i z.out ∧ z.work ≤ columnCost k b c n i := by
  induction i with
  | zero =>
    constructor
    · rfl
    · simp only [makeColumn,columnCost,Nat.zero_mul,Nat.add_zero]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _
  | succ i ih =>
    obtain ⟨d,w⟩ := ih (Nat.le_of_succ_le le)
    have u := visit_work (fun v _ => (d.solve_row l a le v).2) l
    constructor
    · simp only [Column,makeColumn,visit_out,(d.solve_row l a le _).1]
    · simp only [makeColumn,columnCost,Nat.succ_mul i] at w ⊢
      omega

def solve (k b n : Nat) (price : V × V → Eval Fraction)
    (vs : List V) (e : V × V) :=
  let a := makeColumn k b n price vs e.2 n
  let d := readPath k a.out e.1
  (⟨d.out,a.work+d.work+6⟩ : Eval _)

def solveCost (k b c n : Nat) := columnCost k b c n n+readPathCost k+6

theorem solve_spec (l : I.vertices.length ≤ k) (a : ArcEval b c price g₀)
    (n : Nat) (e : V × V) :
    let z := solve k b n price I.vertices e
    z.out = Discount.solveTo I g₀ e.2 n e.1 ∧ z.work ≤ solveCost k b c n ∧
      z.out.length ≤ n+1 := by
  obtain ⟨d,w⟩ := column_spec l a (Nat.le_refl n) e.2
  obtain ⟨eq,u⟩ := d.read l e.1
  refine ⟨eq,Nat.add_le_add_right (Nat.add_le_add w u) _,?_⟩
  simp only [solve,eq]
  exact (Discount.solve_spec ..).2

def send (k b n : Nat) (price : V × V → Eval Fraction) (vs : List V) (qs : List (V × V)) :=
  many (solve k b n price vs) qs

def sendCost (k b c n m : Nat) := manyCost m (solveCost k b c n) (n+1)

theorem send_spec (l : I.vertices.length ≤ k) (a : ArcEval b c price g₀)
    (h : qs.length ≤ m) (n : Nat) :
    let z := send k b n price I.vertices qs
    z.out = Discount.routeAll I g₀ n qs ∧ z.work ≤ sendCost k b c n m ∧
      z.out.length ≤ m*(n+1) := by
  induction qs generalizing m with
  | nil => exact ⟨rfl,by simp [send,sendCost,many,manyCost],Nat.zero_le _⟩
  | cons e es ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      obtain ⟨d,w,y⟩ := ih (Nat.le_of_succ_le_succ h)
      obtain ⟨r,c,x⟩ := solve_spec l a n e
      refine ⟨congr (congrArg List.append r) d,?_,?_⟩
      · simp only [send,many,sendCost,manyCost,Nat.succ_mul m] at w ⊢
        omega
      · simp only [send,many,List.length_append,Nat.succ_mul m] at y ⊢
        omega

end Flow

end Orienteering.Binary
