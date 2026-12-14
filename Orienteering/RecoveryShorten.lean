import Orienteering.RecoveryExtract

namespace Orienteering.Discount.Recovery.Pairing
open DP Growth Growth.Meter Poly
variable {V : Type} [DecidableEq V] {x y : V} {es ds qs : List (V × V)}
  {src dst : List V} {n m k h : Nat}

def suffix (v x : V) : List (V × V) → Result (List (V × V))
  | [] => ⟨[],1⟩
  | e::es => if v=x then ⟨e::es,3⟩ else
    let t := suffix v e.2 es
    ⟨t.out,t.work+4⟩

theorem suffix_eq (v x : V) (es : List (V × V)) :
    (suffix v x es).out = fromHere v x es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [suffix,fromHere]; split <;> simp [ih]

theorem suffix_le (v x : V) (es : List (V × V)) :
    (suffix v x es).out.length ≤ es.length ∧ (suffix v x es).work ≤ es.length*4+1 := by
  induction es generalizing x with
  | nil => simp [suffix]
  | cons e es ih =>
    specialize ih e.2
    rw [suffix]
    split <;> simp only [List.length_cons] <;> omega

def shortenPath : List (V × V) → Result (List (V × V))
  | [] => ⟨[],1⟩
  | e::es =>
    let p := shortenPath es
    let a := e.2 :: p.out.map Prod.snd
    let z := if e.1 ∈ a then suffix e.1 e.2 p.out else (⟨e::p.out,3⟩ : Result _)
    ⟨z.out,p.work+z.work+7*p.out.length+12⟩

theorem shorten_eq (es : List (V × V)) : (shortenPath es).out = simplify es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [shortenPath,simplify,ih]
    split <;> simp [suffix_eq]

theorem shorten_le (h : es.length ≤ n) :
    (shortenPath es).out.length ≤ es.length ∧
    (shortenPath es).work ≤ es.length*(11*n+16)+1 := by
  induction es with
  | nil => simp [shortenPath]
  | cons e es ih =>
    rw [List.length_cons] at h
    specialize ih (by omega)
    have a := suffix_le e.1 e.2 (shortenPath es).out
    rw [shortenPath,List.length_cons,Nat.succ_mul es.length (11*n+16)]
    simp only
    split
    · omega
    · simp only [List.length_cons]; omega

end Orienteering.Discount.Recovery.Pairing
