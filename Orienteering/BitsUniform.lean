import Orienteering.BitsFlowSize

namespace Orienteering.Bits

open Poly Discount.Recovery Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable {N n k p G b j m c H y z B : Nat}

theorem grid_increase (a : G ≤ H) (d : b ≤ B) : gridBits G b ≤ gridBits H B := by
  unfold gridBits priceBits crossingBits inputBits
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem growth_increase (a : N ≤ H) (d : b ≤ B) (e : j ≤ y) :
    growthBits N b j ≤ growthBits H B y := by
  unfold growthBits inputBits
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem zone_increase (a : N ≤ H) (u : n ≤ H) (v : k ≤ H) (w : p ≤ H) (d : b ≤ H)
    (j₀ : j ≤ y) : zoneBits N n k p b b j ≤ zoneBits H H H H H H y := by
  have h := growth_increase a d j₀
  unfold zoneBits limitBits frameRoom
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

open Nat (add_le_add mul_le_mul add_le_add_right add_le_add_left)

theorem flow_increase (a : n ≤ H) (u : k ≤ H) (s : p ≤ H) (g : m ≤ z) (h : b ≤ B) :
    flowBits b n k p m ≤ flowBits B H H H z := by
  have x := mul_le_mul u (add_le_add_right a 1)
  have y := add_le_add_right x 2
  have cap : ceilingBound n k p ≤ ceilingBound H H H := mul_le_mul s (mul_le_mul y y)
  have count : Fraction.count n k p ≤ Fraction.count H H H := mul_le_mul s cap
  have resp : responseSize n k p ≤ responseSize H H H := mul_le_mul count x
  have room : roundingRoom n k p m ≤ roundingRoom H H H z :=
    add_le_add_right (add_le_add (Nat.mul_le_mul_left 3 a)
      (Nat.mul_le_mul_left 2 (add_le_add g resp))) 1
  have price : priceCap n k p ≤ priceCap H H H :=
    mul_le_mul count (add_le_add_right (add_le_add cap x) 3)
  have term := add_le_add_right (add_le_add h (add_le_add_right (add_le_add price cap) 1)) 1
  have toll : flowPriceBits b n k p m ≤ flowPriceBits B H H H z :=
    add_le_add_right (add_le_add (add_le_add cap h) (mul_le_mul term g)) 1
  have rc : residualBits m b ≤ residualBits z B :=
    add_le_add_right (add_le_add h (mul_le_mul (add_le_add_right h 1) g)) 1
  have r := add_le_add h rc
  have sq := mul_le_mul room room
  have path := mul_le_mul (add_le_add_right toll 1) (add_le_add_right a 1)
  have rate := add_le_add_right (add_le_add (mul_le_mul (add_le_add_right (add_le_add sq r) 1) room)
    (mul_le_mul (add_le_add_right (add_le_add r (add_le_add sq room)) 1) room)) 1
  have wt := add_le_add count (mul_le_mul room (add_le_add_right (add_le_add sq room) 3))
  exact add_le_add (add_le_add (add_le_add price path) rc)
    (add_le_add rate (add_le_add (add_le_add_right (add_le_add wt room) 2) (add_le_add sq room)))

def joint (N n k p G b : Nat) :=
  flowBits (zoneBits N n k p b b (gridBits G b)) n k p (frameRoom N)

theorem joint_bound (a : N ≤ H) (u : n ≤ H) (v : k ≤ H) (w : p ≤ H) (d : b ≤ H)
    (e : G ≤ H) : joint N n k p G b ≤ joint H H H H H H :=
  flow_increase u v w (Nat.mul_le_mul (Nat.mul_le_mul_left 3 a) a)
    (zone_increase a u v w d (grid_increase e d))

theorem joint_poly : Poly (fun H => joint H H H H H H) :=
  flow_bits_poly input input input
    (zone_bits_poly input input input input input input (grid_bits_poly input input))
    (((constant 3).times input).times input)

end Orienteering.Bits
