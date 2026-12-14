import Orienteering.BitsTotals
import Orienteering.RecoveryFraction

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

theorem Size.two : Size 1 2 := Size.nat (m := 2) (by decide)

theorem cross_size (q : Block V) (e : V × V) : Size 0 (crosses q e) :=
  (crossing q e).size (by decide) (by decide)

theorem load_size (q : Block V) (es : List (V × V)) : Size es.length (load q es) := by
  have a := Scale.total (f := crosses q) (es := es) (fun e _ => crossing q e)
  rw [Nat.zero_add] at a
  exact a.size (by decide) (one_le_pow _)

theorem Size.clip (a : Size b K) (l : Size c x) : Size (b+c) (Discount.clip K x) := by
  unfold Discount.clip
  split
  · exact Size.zero _
  split
  · exact a.mono (by omega)
  · exact l.mono (by omega)

structure PriceBounds (n b c : Nat) (ps : Prices V) : Prop where
  len : ps.length ≤ n
  weight : ∀ p ∈ ps, Size b p.1.weight
  value : ∀ p ∈ ps, Size c p.2

theorem initial_bound (sz : bs.length ≤ n) (h : ∀ q ∈ bs, Size b q.weight) :
    PriceBounds n b 0 (initial bs) := by
  constructor
  · simpa [initial] using sz
  · intro r m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact h q hq
  · intro r m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact Size.zero _

theorem PriceBounds.update (a : PriceBounds n b c ps) (d : Size k K)
    (sz : us.length ≤ m) : PriceBounds n b (c+(k+m+3)) (Discount.update K us ps) := by
  constructor
  · simpa [Discount.update] using a.len
  · intro r h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact a.weight q hq
  · intro r h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have shift := (load_size q.1 us).sub Size.two
    exact (d.clip ((a.value q hq).add shift)).mono (by omega)

theorem PriceBounds.renew (a : PriceBounds n b c ps) (d : Size k K)
    (sz : us.length ≤ m) (j : Nat) :
    PriceBounds n b (c+(k+m+3)) (Fraction.renew K j us ps).out := by
  rw [(Fraction.renew_spec ..).1]
  exact a.update d sz

end Orienteering.Bits
