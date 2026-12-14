import Orienteering.BinaryJournal

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}


/-- The first term bounds the common denominator of the data and clock.
The multiplier contributes its own denominator. -/
def capacity (k b j H : Nat) :=
  inputBits k (k+b)+j+2*(5*H)+k+H+4

theorem start_track (h : Data k T I B) (A : V → Bool)
    (d : Size b t) (a : Size j x) (l : n ≤ H) :
    ∃ D, let u := inputBits I.vertices.length (k+b)+j
      let w := capacity k b j H
      Track D u 0 w n I (Growth.start I A x) ∧ Dyad D u 0 t := by
  have raw := h.raw.mono (Nat.le_add_right k b)
  obtain ⟨D,z⟩ := raw.data (d.mono (Nat.le_add_left b k))
  have f := z.start_at A a
  have c := input_mono (b := k+b) h.size
  have len := h.size
  refine ⟨D*x.den,⟨Nat.mul_pos z.pos (Nat.pos_of_ne_zero x.den_nz),prod_pow z.den a.2,
    fun u v => (z.dist u v).extend a.2,f.state,?_,?_,?_⟩,f.time⟩
  · unfold capacity; omega
  · simp only [Growth.start,capacity]; omega
  · simp only [Growth.start,capacity]; omega

def produce (T : Tables V) (k j : Nat) (flags : List V) (p : Fraction) :=
  let w := capacity k 0 j (3*k)
  let z := seedState T k j flags p
  let a := simulate T k w z.out (3*T.vertices.length)
  (⟨a.out,z.work+a.work+16*(k+1)⟩ : Eval _)

def produceCost (k j : Nat) :=
  fillCost k (depositCost k j)+simulateCost k (capacity k 0 j (3*k)) (3*k)+16*(k+1)

theorem produce_spec (h : Data k T I B) (a : Flags k flags A) (d : Holds j p x) :
    let z := produce T k j flags p
    DescribesRun I (capacity k 0 j (3*k)) z.out (Growth.run I A x) ∧
    z.work ≤ produceCost k j := by
  have l := Nat.mul_le_mul_left 3 h.size
  obtain ⟨D,f,_⟩ := start_track h A (Size.zero 0) d.size l
  obtain ⟨v,c⟩ := initialize_spec h a d
  obtain ⟨z,w⟩ := v.simulate_spec h f
  have b : simulateCost k (capacity k 0 j (3*k)) (3*I.vertices.length) ≤
      simulateCost k (capacity k 0 j (3*k)) (3*k) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _
  simp only [produce,h.vertices]
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add c (Nat.le_trans w b)) _⟩

end Forest

end Orienteering.Binary
