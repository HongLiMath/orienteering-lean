import Orienteering.BinaryTransform

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} {e : DP.Arc V} {es : List (DP.Arc V)}
  {net : Program.Network V} {A : List (Arc V)} {g : DP.Graph V}
variable {w : Label V} {ws : List (Label V)}

variable {Z : Net V} {H K : Nat} {prices : List Rat} {inputs : List Fraction}


def perNet (k n : Nat) (inputs : List Fraction) (net : Program.Network V) :=
  let z := readNet k net
  let y := visit (fun p => compile k n p z.out) inputs
  (⟨y.out,z.work+y.work+4⟩ : Eval _)

def perCost (k n m H : Nat) := netCost k m + visitCost H (compileCost k n m) + 4

theorem per_net (a : ArcBounds k net) (l : net.arcs.length ≤ m)
    (d : Paired (Holds b) inputs prices) (len : prices.length ≤ H)
    (w : Program.columns n + tickBits n b ≤ k) :
    Paired (Copy k) (perNet k n inputs net).out (prices.map (Program.compile net n)) ∧
    (perNet k n inputs net).work ≤ perCost k n m H := by
  obtain ⟨c,u⟩ := read_net a l
  obtain ⟨e,r⟩ := compile_scales c d w l len
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add u r) _⟩

def byRadii (k n : Nat) (inputs : List Fraction) (nets : List (Program.Network V)) :=
  many (perNet k n inputs) nets

def radiiCost (k n m H K : Nat) := manyCost K (perCost k n m H) H

theorem by_radii {nets : List (Program.Network V)}
    (h : ∀ net ∈ nets, ArcBounds k net ∧ net.arcs.length ≤ m) (l : nets.length ≤ K)
    (d : Paired (Holds b) inputs prices) (len : prices.length ≤ H)
    (w : Program.columns n + tickBits n b ≤ k) :
    Paired (Copy k) (byRadii k n inputs nets).out
      (nets.flatMap fun z => prices.map (Program.compile z n)) ∧
    (byRadii k n inputs nets).work ≤ radiiCost k n m H K := by
  let f := perNet k n inputs (V := V)
  let g := fun z : Program.Network V => prices.map (Program.compile z n)
  have e : ∀ z ∈ nets, Paired (Copy k) (f z).out (g z) ∧
      (f z).work ≤ perCost k n m H ∧ (g z).length ≤ H := by
    intro z m
    obtain ⟨p,r⟩ := per_net (h _ m).1 (h _ m).2 d len w
    exact ⟨p,r,Nat.le_trans (Nat.le_of_eq (List.length_map ..)) len⟩
  obtain ⟨p,r,_⟩ := many_spec e
  exact ⟨p,Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)⟩

end Orienteering.Binary
