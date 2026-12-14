import Orienteering.BitsQuote

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

/-- State entering round i, obtained using the very same batch and
renew operations as the metered run. -/
def pricesAt [DecidableEq V] (I : Instance V) (g : V × V → Rat)
    (qs : List (V × V)) (n j m : Nat) (K : Rat) (ps : Prices V) : Nat → Prices V
  | 0 => ps
  | i+1 =>
    let z := pricesAt I g qs n j m K ps i
    let u := Fraction.batch I g qs n j m K z
    (Fraction.renew K j u.out z).out

theorem prices_split [DecidableEq V] (I : Instance V) (g : V × V → Rat)
    (qs : List (V × V)) (n j m : Nat) (K : Rat) (ps : Prices V) (i a : Nat) :
    (Fraction.run I g qs n j m K ps (i+a)).out =
    (Fraction.run I g qs n j m K ps i).out ++
    (Fraction.run I g qs n j m K (pricesAt I g qs n j m K ps i) a).out := by
  induction i generalizing a with
  | zero => simp [Fraction.run,pricesAt]
  | succ i ih =>
    rw [show i+1+a = i+(a+1) by omega,ih (a+1),
      show i+1 = i+(0+1) from rfl]
    have eq := ih 1
    rw [eq]
    simp only [Fraction.run,pricesAt,List.append_nil,List.append_assoc]

theorem PriceBounds.rounds [DecidableEq V] (a : PriceBounds m b c ps) (u : Size k K)
    (I : Instance V) (g : V × V → Rat) (qs : List (V × V)) (n j i : Nat) :
    PriceBounds m b (c+i*(k+qs.length*(n+1)+3)) (pricesAt I g qs n j m K ps i) := by
  induction i with
  | zero => simpa [pricesAt] using a
  | succ i ih =>
    let z := pricesAt I g qs n j m K ps i
    have sz : (Fraction.batch I g qs n j m K z).out.length ≤ qs.length*(n+1) := by
      rw [Fraction.batch_eq]
      exact (route_spec ..).size
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.renew u sz j

theorem PriceBounds.mono (a : PriceBounds m b c ps) (h : c ≤ l) :
    PriceBounds m b l ps := ⟨a.len,a.weight,fun q mem => (a.value q mem).mono h⟩

def updateBits (k n q T : Nat) := T*(k+q*(n+1)+3)

theorem price_prefix [DecidableEq V] (I : Instance V) (g : V × V → Rat)
    (qs : List (V × V)) (n j p : Nat) (l : bs.length ≤ m)
    (h : ∀ q ∈ bs, Size b q.weight) (le : k ≤ iterations qs n p) :
    let K := ceilingRate qs n p
    let T := iterations qs n p
    PriceBounds m b (updateBits K n qs.length T)
      (pricesAt I g qs n j m K (initial bs) k) := by
  have a := (initial_bound l h).rounds (Size.index (Nat.le_refl (ceilingRate qs n p))) I g qs n j k
  rw [Nat.zero_add] at a
  exact a.mono (Nat.mul_le_mul_right _ le)

end Orienteering.Bits
