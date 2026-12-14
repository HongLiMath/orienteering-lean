import Orienteering.BitsRound
import Orienteering.BitsRounds

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

variable {z z' : Discount.State V E} {I : Instance V}

def rateBits (n b : Nat) :=
  (n*n+b+1)*n + (b+(n*n+n)+1)*n + 1

theorem rate_bound (ends : E → V × V) (h : ∀ e, Size b (f e))
    (q : ∀ r ∈ bs, Size b r.weight) (sz : es.length ≤ n) (len : bs.length ≤ n)
    (w : E → Rat) (dir : ∀ e, Scale 1 (n*n) (d e)) :
    Size (rateBits n b) (rate ends f es bs w d) := by
  have left : Size ((n*n+b+1)*es.length) (total (fun e => d e * f e) es) :=
    Size.total fun e _ => ((dir e).size (by decide) (one_le_pow _)).mul (h e)
  have right : Size ((b+(n*n+n)+1)*bs.length)
      (total (fun r => if mass ends es w r ≤ 2 then 0
        else r.weight * mass ends es d r) bs) := by
    apply Size.total
    intro r hr
    split
    · exact Size.zero _
    have m := (total_mass ends r (es := es) (w := d) (fun e _ => dir e)).size
      (by decide) (one_le_pow _)
    exact (q _ hr).mul (m.mono (by omega))
  exact (left.mono (Nat.mul_le_mul_left _ sz)).add (right.mono (Nat.mul_le_mul_left _ len))

theorem ratio_size (h : Ratio D b c t) (p : 0 < D) (sz : D ≤ 2^b) :
    Size (b+c) t := by
  obtain ⟨M,m,u,v⟩ := h
  exact (v.mono (Nat.le_add_right ..)).size (Nat.mul_pos p m) (prod_pow sz u)

theorem limit_operands (h : Weights n b z) (ends : E → V × V) (bs : List (Block V))
    (g : ∀ e, Scale 1 (n*n) (d e)) :
    let ls := limits ends z.es bs z.w d
    (∀ r ∈ ls, Size (b+n+2) r.room ∧ Size (n*n+n) r.rate) ∧
    (∀ vs : List Limit, vs ⊆ ls →
      Size (b+n+2+(n*n+n)) (Limit.step vs)) := by
  obtain ⟨D,p,sz,u⟩ := h.scaled
  have a := limits_bound sz u g h.size ends bs
  have ds := Nat.le_trans sz (pow_mono (show b ≤ b+n+2 by omega))
  constructor
  · intro r m
    exact ⟨(a r m).1.size p ds,(a r m).2.size (by decide) (one_le_pow _)⟩
  · intro vs sub
    exact ratio_size (ratio_step (fun r m => a r (sub m))) p ds

end Orienteering.Bits
