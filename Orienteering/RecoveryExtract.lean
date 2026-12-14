import Orienteering.BandDualRecords

namespace Orienteering.Discount.Recovery.Pairing
open DP Growth Growth.Meter Poly
variable {V : Type} [DecidableEq V] {x y : V} {es ds qs : List (V × V)}
  {src dst : List V} {n m k h : Nat}

/-- Each step pays for testing the current sink, finding its first
outgoing arc and erasing one occurrence. The last scan may fail. -/
def scan (a b : Nat) := 6*a + 14*b + 24

def takePath (dst : List V) (x : V) (es : List (V × V)) : Nat → Result (Extract V)
  | 0 => ⟨⟨x,[],es⟩,3⟩
  | n+1 =>
    let k := scan dst.length es.length
    if x ∈ dst then ⟨⟨x,[],es⟩,k+3⟩ else
    match outgoing x es with
    | none => ⟨⟨x,[],es⟩,k+3⟩
    | some a =>
      let p := takePath dst a.2 (es.erase a) n
      ⟨⟨p.out.sink,a::p.out.trail,p.out.rest⟩,k+p.work⟩

theorem takePath_eq (dst : List V) (x : V) (es : List (V × V)) (m : Nat) :
    (takePath dst x es m).out = extract dst x es m := by
  induction m generalizing x es with
  | zero => rfl
  | succ m ih =>
    rw [takePath,extract]
    dsimp only
    split
    · rfl
    cases outgoing x es <;> simp only [ih]

theorem takePath_bound (a : dst.length ≤ k) (b : es.length ≤ n) (x : V) (m : Nat) :
    let z := takePath dst x es m
    z.out.trail.length ≤ m ∧ z.out.rest.length ≤ n ∧ z.work ≤ m*scan k n+3 := by
  induction m generalizing x es with
  | zero => simp [takePath,b]
  | succ m ih =>
    have pay : scan dst.length es.length ≤ scan k n := by unfold scan; omega
    rw [takePath, Nat.succ_mul]
    simp only
    split
    · simp only [List.length_nil]; omega
    split
    · simp only [List.length_nil]; omega
    rename_i e _
    have h := ih (es:=es.erase e) (Nat.le_trans (List.erase_sublist.length_le) b) e.2
    simp only [List.length_cons] at *
    omega

end Orienteering.Discount.Recovery.Pairing
