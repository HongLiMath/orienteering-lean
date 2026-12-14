import Orienteering.BandAxisPlace

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {pieces : List (List (Trip V))} {k : Nat}

def ClosePair (I : Instance V) (g : Rat) (us : List V) (e : V × V) :=
  ∃ z ∈ us, I.d z e.1 ≤ 2*g ∧ I.d z e.2 ≤ 2*g

theorem close_pair (dir : Carve.Directed I g n k x y qs es pieces) (m : e ∈ es) :
    ClosePair I g (pieces.flatten.map Trip.src) e := by
  classical
  let E := pieces.flatten.flatMap Trip.arcs
  let P := ClosePair I g (pieces.flatten.map Trip.src)
  let price (e : V × V) : Rat := if P e then 0 else 1
  have sym (u v : V) : price (u,v) = price (v,u) := by
    have iff : P (u,v) ↔ P (v,u) := by
      constructor <;> rintro ⟨a,m,b,c⟩ <;> exact ⟨a,m,c,b⟩
    simp [price,iff]
  have no : total price E = 0 := by
    rw [← sum_zero E]
    apply congr_total
    intro e me
    obtain ⟨trip,mt,h⟩ := List.mem_flatMap.mp me
    exact if_pos ⟨_,List.mem_map.mpr ⟨_,mt,rfl⟩,(dir.short trip mt).close _ h⟩
  have le := one_le es (f := price) (fun _ _ => by unfold price; split <;> decide) m
  have eq : total price E = total price es := dir.cost price sym
  rw [← eq,no] at le
  by_cases h : P e
  · exact h
  rw [show price e = 1 from if_neg h] at le
  exact False.elim (Rat.not_le.mpr (by decide : (0:Rat) < 1) le)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
