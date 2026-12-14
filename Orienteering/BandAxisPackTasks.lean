import Orienteering.BandAxisPackGroups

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

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}

variable {lo hi : Strip.State V} {R₀ : Rat}

variable {plan₀ : Carve.Plan V} {s₀ : Settings V}


/-- Each task first scans the list of demands. Membership of the
source is decided by walking the current ball. -/
def prepareGroups (I : Instance V) (g : Rat) (D H : Nat) (Z : List V) (u : Carve.Plan V) :=
  let bs := balls I (10*g) D H u.starts.length u.starts
  let t := Meter.walk (fun c : List V =>
    ⟨Carve.task I g Z u.keep c,8*(u.keep.length+1)*(c.length+1)⟩) bs.out
  (⟨t.out.filter (fun j => !j.qs.isEmpty),
    bs.work+t.work+4*t.out.length+6⟩ : Result _)

def groupWork (D H M : Nat) :=
  1+M*ballWork D H M+counted M (8*(M+1)*(M+1))+4*M+6

theorem groups_eq (I : Instance V) (g : Rat) (D H : Nat) (Z : List V) (u : Carve.Plan V) :
    (prepareGroups I g D H Z u).out = u.groups I g D H Z := by
  simp only [prepareGroups,balls_eq,Meter.walk_out,Carve.Plan.groups,Carve.jobs]

theorem groups_le (I : Instance V) (g : Rat) (D H : Nat) (Z : List V)
    (u : Carve.Plan V) (a : u.starts.length ≤ M) (b : u.keep.length ≤ M) :
    (prepareGroups I g D H Z u).work ≤ groupWork D H M := by
  let bs := balls I (10*g) D H u.starts.length u.starts
  have count : bs.out.length ≤ M := by
    unfold bs; rw [balls_eq]; exact Nat.le_trans (clusters ..) a
  obtain ⟨le,each⟩ := balls_le I (10*g) D H u.starts.length a
  dsimp only [prepareGroups]
  rw [Meter.walk_out,List.length_map]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _)) (mapped count ?_).work)
    (Nat.mul_le_mul_left _ count)) _
  intro t m
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.add_le_add_right b 1))
    (Nat.add_le_add_right (each t m) 1)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
