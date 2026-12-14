import Orienteering.BitsUpdate

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

def tollBits (n b c k : Nat) := k + b + (b+(c+k+1)+1)*n + 1

theorem PriceBounds.toll (a : PriceBounds n b c ps) (d : Size k K)
    (g₀ : ∀ e, Size b (g e)) (e : V × V) :
    Size (tollBits n b c k) (Discount.toll g K ps e) := by
  have sum : Size ((b+(c+k+1)+1)*ps.length)
      (total (fun p => p.1.weight * (p.2-K) * crosses p.1 e) ps) :=
    Size.total fun q m => ((a.weight q m).mul ((a.value q m).sub d)).mul (cross_size q.1 e)
  have bound := sum.mono (Nat.mul_le_mul_left _ a.len)
  exact (d.mul (g₀ e)).add bound

theorem PriceBounds.quote (a : PriceBounds n b c ps) (d : Size k K)
    (g₀ : ∀ e, Size b (g e)) (e : V × V) (j : Nat) :
    Size (tollBits n b c k) (Fraction.quote g j K e ps).out := by
  rw [(Fraction.quote_spec ..).1]
  exact a.toll d g₀ e

theorem PriceBounds.path (a : PriceBounds n b c ps) (d : Size k K)
    (g₀ : ∀ e, Size b (g e)) (j : Nat) (len : us.length ≤ m) :
    Size ((tollBits n b c k+1)*m)
      (total (fun e => (Fraction.quote g j K e ps).out) us) :=
  (Size.total (es := us) (f := fun e => (Fraction.quote g j K e ps).out)
    (fun e _ => a.quote d g₀ e j)).mono (Nat.mul_le_mul_left _ len)

theorem residual_size (g₀ : ∀ e, Size b (g e)) (h : ∀ q ∈ bs, Size b q.weight)
    (l : bs.length ≤ n) (e : V × V) :
    Size (b + (b+1)*n + 1) (residual g bs e) := by
  have sum : Size ((b+1)*bs.length) (total (fun q => q.weight * crosses q e) bs) :=
    Size.total fun q m => (h q m).mul (cross_size q e)
  exact (g₀ e).sub (sum.mono (Nat.mul_le_mul_left _ l))

end Orienteering.Bits
