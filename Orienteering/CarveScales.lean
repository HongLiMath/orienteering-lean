import Orienteering.CarveLayers

namespace Orienteering.Discount.Carve

/- Let p bound the number of directed pieces, T bound the sampled
variation in units of R, and E be the reciprocal accuracy. The mesh is
R/H^3. The radius is linear in H in mesh units, so the price of deleting
one span is also linear. Allowing Y*H requests in a group leaves room
for both this price and the cost of changing paths within a group. -/
structure Scales (p T E : Nat) where
  D : Nat
  Y : Nat
  H : Nat
  pos : 0 < D
  yp : 0 < Y
  enough : p*T < H
  boundary : 4*E*(p*T) ≤ D
  spans : 164*E*p*D*(p*T) ≤ Y
  changes : 176*E*Y*D ≤ H

def scales (p T E : Nat) : Scales p T E :=
  let D := 4*E*(p*T)+1
  let Y := 164*E*p*D*(p*T)+1
  ⟨D,Y,176*E*Y*D+p*T+1,Nat.succ_pos _,Nat.succ_pos _,
    Nat.lt_succ_of_le (Nat.le_add_left _ _),Nat.le_succ _,Nat.le_succ _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)⟩

namespace Scales
variable {p T E : Nat} (s : Scales p T E)

def units := s.H^3
def samples := T*s.units
def maximum := (p*T)*s.units
def cap := s.Y*s.H
def extent := 10*layers s.D s.H
def diameter := 4*s.extent+16

theorem positive : 0 < s.H := Nat.lt_of_le_of_lt (Nat.zero_le _) s.enough
theorem up : 0 < s.units := Nat.pow_pos s.positive
theorem fits : s.maximum < s.H^4 := by
  rw [maximum,units,show s.H^4 = s.H*s.H^3 by grind]
  exact Nat.mul_lt_mul_of_pos_right s.enough s.up

theorem volume (m : Nat) (le : m ≤ p) : m*s.samples ≤ s.maximum := by
  rw [maximum,samples,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)

theorem cap_budget : E*(s.cap*s.diameter) ≤ s.units := by
  have one : 1 ≤ s.D*s.H := Nat.mul_pos s.pos s.positive
  have top : s.diameter ≤ 176*s.D*s.H := by
    unfold diameter extent layers
    grind
  calc
    _ ≤ E*(s.cap*(176*s.D*s.H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ top)
    _ = (176*E*s.Y*s.D)*s.H^2 := by unfold cap; grind
    _ ≤ s.H*s.H^2 := Nat.mul_le_mul_right _ s.changes
    _ = _ := by unfold units; grind

theorem pay_boundary {u : Nat} (low : s.D*u ≤ s.maximum) : 2*E*(u*2) ≤ s.units := by
  apply Nat.le_of_mul_le_mul_left _ s.pos
  calc
    _ = 4*E*(s.D*u) := by grind
    _ ≤ 4*E*s.maximum := Nat.mul_le_mul_left _ low
    _ = (4*E*(p*T))*s.units := by rw [maximum,← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ s.boundary

theorem pay_spans {v m : Nat} (mp : m ≤ p) (low : v*(s.cap+1) ≤ s.maximum) :
    2*E*(m*v*(2*s.extent+2)) ≤ s.units := by
  have one : 1 ≤ s.D*s.H := Nat.mul_pos s.pos s.positive
  have top : 2*s.extent+2 ≤ 82*s.D*s.H := by unfold extent layers; grind
  have count : v*(s.Y*s.H) ≤ s.maximum :=
    Nat.le_trans (Nat.mul_le_mul_left v (Nat.le_succ s.cap)) low
  apply Nat.le_of_mul_le_mul_left _ s.yp
  calc
    _ ≤ s.Y*(2*E*(p*v*(82*s.D*s.H))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ mp) top))
    _ = 164*E*p*s.D*(v*(s.Y*s.H)) := by grind
    _ ≤ 164*E*p*s.D*s.maximum := Nat.mul_le_mul_left _ count
    _ = (164*E*p*s.D*(p*T))*s.units := by rw [maximum,← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ s.spans

theorem pay {u v m : Nat} (mp : m ≤ p) (low : s.D*u ≤ s.maximum)
    (big : v*(s.cap+1) ≤ s.maximum) :
    E*(u*2 + m*v*(2*s.extent+2)) ≤ s.units := by
  have a := s.pay_boundary low
  have b := s.pay_spans mp big
  rw [Nat.mul_add]
  rw [Nat.mul_assoc 2] at a b
  omega

end Scales

end Orienteering.Discount.Carve
