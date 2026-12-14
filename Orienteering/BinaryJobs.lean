import Orienteering.BinaryPriceCap

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

structure InputJob where
  U : Type
  eq : DecidableEq U
  data : Tables U
  keep : List U

def pack (T : Tables V) (flags : List V) : InputJob := ⟨V,inferInstance,T,flags⟩

inductive HasJob (k : Nat) : InputJob → Param.Job → Prop where
  | make {V : Type} [DecidableEq V] {T : Tables V} {I : Instance V} {B : Rat}
      {flags : List V} {A : V → Bool} :
      Data k T I B → Flags k flags A → HasJob k (pack T flags) (Param.job I A)

inductive HasJobs (k : Nat) : List InputJob → List Param.Job → Prop where
  | nil : HasJobs k [] []
  | cons {J P js ps} : HasJob k J P → HasJobs k js ps → HasJobs k (J::js) (P::ps)

variable {J : InputJob} {P : Param.Job} {js : List InputJob} {ps : List Param.Job}

def InputJob.ceiling (z : InputJob) (k : Nat) (p : Fraction) :=
  @upper z.U z.eq z.data k p

def InputJob.points (z : InputJob) (k : Nat) (p q r : Fraction) (m : Nat) :=
  @localPoints z.U z.eq z.data k z.keep p q r m

theorem HasJob.upper (h : HasJob k J P) (s : Holds k p limit) :
    Holds (2*k+1) (J.ceiling k p).out (Growth.upper P.data limit) ∧
    (J.ceiling k p).work ≤ upperCost k := by
  cases h with
  | make a _ => exact upper_spec a s

theorem HasJob.local_spec (h : HasJob k J P)
    (u : Holds (2*k+1) p hi) (a : 0 ≤ hi) (v : Holds k q limit)
    (s : Holds k r η) (le : m ≤ k) :
    let z := J.points k p q r m
    Paired (Holds (gridWidth k)) z.out (P.points hi limit η m) ∧
    z.work ≤ localCost k ∧ (P.points hi limit η m).length ≤ Param.pointCount k := by
  cases h with
  | make i f => exact Forest.local_spec i f u a v s le

theorem HasJobs.length (h : HasJobs k js ps) : js.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons,List.length_cons,ih]

end Forest

end Orienteering.Binary
