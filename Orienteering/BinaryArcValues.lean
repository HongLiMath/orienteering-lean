import Orienteering.BinaryGridFlowPoly

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}

abbrev Values (E : Type) := List (E × Fraction)

def fetch (k n : Nat) (xs : Values E) (e : E) := lookup (2*(k+n+1)) e xs

def fetchCost (k n : Nat) := n*(4*(2*(k+n+1)+1))+2

structure Fits (k n b : Nat) (xs : Values E) (es : List E) (d : E → Rat) : Prop where
  short : xs.length ≤ n
  atKey : ∀ e ∈ es, Holds b (fetch k n xs e).out (d e)

structure Encodes (k n : Nat) (xs : Values E) (d : E → Rat) : Prop where
  atKey : ∀ e, Represents (fetch k n xs e).out (d e)

variable {xs : Values E}

theorem fetch_work (k : Nat) (s : xs.length ≤ n) (e : E) :
    (fetch k n xs e).work ≤ fetchCost k n :=
  Nat.le_trans (lookup_work ..) (Nat.add_le_add_right (Nat.mul_le_mul_right _ s) _)

theorem Encodes.empty (k n : Nat) : Encodes k n ([] : Values E) (fun _ => 0) :=
  ⟨fun _ => zero_rep⟩

theorem Encodes.cons (u : Encodes k n xs d) (a : E) (v : Represents p x) :
    Encodes k n ((a,p)::xs) (Discount.put a x d) := by
  constructor
  intro e
  simp only [fetch,lookup,Discount.put]
  split
  · exact v
  · exact u.atKey e

theorem Fits.restrict (u : Fits k n b xs es d) (l : us ⊆ es) : Fits k n b xs us d :=
  ⟨u.short,fun e he => u.atKey e (l he)⟩

theorem Fits.mono (u : Fits k n b xs es d) (l : b ≤ c) : Fits k n c xs es d :=
  ⟨u.short,fun e he => (u.atKey e he).mono l⟩

end Rounding

end Flow

end Orienteering.Binary
