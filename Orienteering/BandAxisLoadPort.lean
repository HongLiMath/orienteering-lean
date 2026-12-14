import Orienteering.BandAxisRecoverAll

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}


/-- The two endpoint records are fetched once before testing nesting
and computing the reward of the newly visited vertices. -/
def readPort (I : Instance V) (a b : V) (ps : List (Port V)) (i : Nat) : Result (Port V) :=
  ⟨atPort I a b ps i,4*(ps.length+1)⟩

omit [DecidableEq V] in
theorem past_bound (ok : ∀ p ∈ ports, p.past.length ≤ I.vertices.length)
    (a b : V) (i : Nat) : (atPort I a b ports i).past.length ≤ I.vertices.length := by
  unfold atPort
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  cases e : ports[i-1]? with
  | none => exact Nat.zero_le _
  | some p => exact ok _ (List.mem_of_getElem? e)

omit [DecidableEq V] in
theorem back_size (I : Instance V) (a b : V) (mem : p₀ ∈ borders I a b) :
    p₀.past.length ≤ I.vertices.length := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  cases s <;> simp only [Strip.past,Strip.sides]
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · exact List.length_filter_le ..
  · exact List.length_filter_le ..

def inspect (I : Instance V) (a b : V) (ps : List (Port V)) (e : Proposal V) :
    Result (List (DP.Arc V)) :=
  let u := readPort I a b ps e.src
  let v := readPort I a b ps e.dst
  let L := labels I a b ps
  let p := u.out.past.length
  let q := v.out.past.length
  let t := Payload.volume e+2
  let test := 8*(p+1)*(q+1)
  -- A scan of both past lists at each visit, then one membership
  -- scan in the filtered walk for each vertex of the instance.
  let cost := 16*(t+1)*(p+q+I.vertices.length+1)
  ⟨if admissible L (ps.length+1) e then [emitAt I a L e] else [],
    u.work+v.work+test+cost+8⟩

def inspection (N k h : Nat) :=
  4*(k+1)+4*(k+1)+8*(N+1)*(N+1)+16*(h+2+1)*(N+N+N+1)+8

theorem inspect_size (ok : ∀ p ∈ ports, p.past.length ≤ I.vertices.length)
    (ps : ports.length ≤ k) (v : Payload.volume v₀ ≤ h) (a b : V) :
    Fits (inspect I a b ports v₀) (inspection I.vertices.length k h) := by
  have l := past_bound ok a b v₀.src
  have r := past_bound ok a b v₀.dst
  have one := Nat.mul_le_mul_left 4 (Nat.add_le_add_right ps 1)
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.add_le_add_right l 1))
    (Nat.add_le_add_right r 1)
  have w := Nat.mul_le_mul (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add_right v 2) 1))
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add l r) I.vertices.length) 1)
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one one) t) w) 8,?_⟩
  simp only [inspect,inspection]
  split <;> simp

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
