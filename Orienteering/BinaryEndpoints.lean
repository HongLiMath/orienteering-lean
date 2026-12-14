import Orienteering.BinaryLanePoly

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

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}


def Endpoints (g : Program.Network V) :=
  ∀ e ∈ g.arcs, e.src ≤ g.sink ∧ e.dst ≤ g.sink

theorem endpoints_book (I : Instance V) (s t : V) (D : Draft V)
    (extra : ∀ o ∈ D.extraWalks, o.src ≤ (D.makeBook I s t).ports.length+1)
    (rows : ∀ q ∈ D.queries, q.i ≤ (D.makeBook I s t).ports.length+1) :
    Endpoints ((D.makeBook I s t).network I s t) := by
  let z := D.makeBook I s t
  intro e mem
  obtain ⟨o,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  have a := of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
  have eq : (emitAt I s (z.states I s t) o).src = o.src ∧
      (emitAt I s (z.states I s t) o).dst = o.dst := by
    obtain ⟨i,j,q⟩ := o
    cases q <;> exact ⟨rfl,rfl⟩
  simp only [z,Book.states] at eq
  rw [eq.1,eq.2]
  refine ⟨?_,a⟩
  change o.src ≤ z.ports.length+1
  rcases List.mem_append.mp u with f|p
  · rcases List.mem_append.mp f with base|b
    · rcases List.mem_append.mp base with link|one
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp link
        exact index_le I s t D.extraPorts (.before p.1 p.2)
      obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp one
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp w
      exact Nat.le_of_lt_succ (List.mem_range.mp hi)
    exact extra _ b
  obtain ⟨q,hq,w⟩ := List.mem_flatMap.mp p
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp w
  exact rows q hq

theorem endpoints_outer (I : Instance V) (s t : V) (d : Draft (Node V l)) (n : Nat) (R : Rat) :
    let y := RouteTable.outer I s t d n R
    Endpoints ((y.makeBook I s t).network I s t) := by
  apply endpoints_book
  · intro o u
    obtain ⟨lo,_,r⟩ := List.mem_flatMap.mp u
    obtain ⟨hi,_,z⟩ := List.mem_flatMap.mp r
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp z
    exact index_le I s t [] lo
  exact fun _ m => False.elim (List.not_mem_nil m)

end Orienteering.Binary
