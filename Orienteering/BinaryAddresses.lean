import Orienteering.BinaryWalks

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


def stateList (vs : List V) : List (Strip.State V) :=
  .start :: .finish :: (pairs vs).flatMap fun z =>
    [.before z.1 z.2, .after z.1 z.2]

def address (vs : List V) (sink : Nat) : Strip.State V → Nat
  | .start => 0
  | .finish => sink
  | .before x y => (stateList vs).idxOf (.before x y)+1
  | .after x y => (stateList vs).idxOf (.after x y)+1

theorem address_eq (I : Instance V) (ps : List (Port V)) (i : Strip.State V) :
    address I.vertices ((stateList I.vertices).length+ps.length+1) i = index I ps i := by
  cases i <;> rfl

theorem address_net (I : Instance V) (d : Draft V) (s t : V) (i : Strip.State V) :
    address I.vertices ((d.makeBook I s t).network I s t).sink i = portId I d i := by
  have e : ((d.makeBook I s t).network I s t).sink =
      (stateList I.vertices).length+d.extraPorts.length+1 := by
    change (borders I s t ++ d.extraPorts).length+1 = _
    rw [List.length_append,borders,List.length_map]
    rfl
  rw [e]
  exact address_eq ..

theorem many_out {X Y : Type} (f : X → Eval (List Y)) (xs : List X) :
    (many f xs).out = xs.flatMap fun x => (f x).out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [many,List.flatMap_cons,ih]

theorem many_bound {X Y : Type} {f : X → Eval (List Y)} {xs : List X}
    (l : xs.length ≤ n) (h : ∀ x ∈ xs, (f x).work ≤ m ∧ (f x).out.length ≤ k) :
    (many f xs).work ≤ manyCost n m k ∧ (many f xs).out.length ≤ n*k := by
  have r : (many f xs).work ≤ manyCost xs.length m k ∧
      (many f xs).out.length ≤ xs.length*k := by
    clear l
    induction xs with
    | nil => simp [many,manyCost]
    | cons x xs ih =>
      obtain ⟨⟨u,v⟩,t⟩ := List.forall_mem_cons.mp h
      obtain ⟨p,q⟩ := ih t
      simp only [many,List.length_append,List.length_cons,manyCost,Nat.succ_mul xs.length]
      unfold manyCost at p
      omega
  exact ⟨Nat.le_trans r.1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _),
    Nat.le_trans r.2 (Nat.mul_le_mul_right _ l)⟩

end Orienteering.Binary
