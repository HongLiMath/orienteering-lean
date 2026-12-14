import Orienteering.BinaryStatePair

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}


def recoverAll (vs : List V) (J : Tables (Node V l)) (k n m c : Nat) (s t : V)
    (ps : List (Port (Node V l))) (Z : Net (Node V l)) (p : Fraction) :=
  let states := stateList vs
  let one := forPair vs J k n m c s t ps Z p
  let z := many (fun lo => many (one lo) states) states
  (⟨z.out,z.work+32*(Strip.space vs.length+1)⟩ : Eval _)

def allCost (N U k n m c : Nat) :=
  let P := Strip.space N
  let L := Program.columns n+1
  manyCost P (manyCost P (Binary.pairCost N U k n m c) L) (P*L) + 32*(P+1)

theorem Interior.all_pairs (h : Interior k m c J Z₀ p I s t₁ d R) (n : Nat) :
    let z := recoverAll I.vertices J k n m c s t₁ (RouteTable.tab I s t₁ d).ports Z₀ p
    z.out = (RouteTable.outer I s t₁ d n R).extraWalks ∧
    z.work ≤ allCost I.vertices.length (subdivide I l).vertices.length k n m c := by
  let f := forPair I.vertices J k n m c s t₁ (RouteTable.tab I s t₁ d).ports Z₀ p
  have one := h.pair
  have st : (stateList I.vertices).length ≤ Strip.space I.vertices.length :=
    Strip.states_le I
  have row (lo : Strip.State V) := many_bound (f := f lo) st (fun hi _ => (one lo hi n).2)
  have a := many_bound (f := fun lo => many (f lo) (stateList I.vertices)) st (fun lo _ => row lo)
  refine ⟨?_,Nat.add_le_add_right a.1 _⟩
  have eq := fun lo hi => (one lo hi n).1
  simp only [recoverAll,many_out,eq,RouteTable.outer]
  rfl

end Orienteering.Binary
