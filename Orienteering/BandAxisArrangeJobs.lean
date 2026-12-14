import Orienteering.BandAxisPackTasks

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


def arrangeJobs (s : Settings V) (I : Instance V) (Z : List V) :
    List (Part V) → Result (Layout V)
  | [] => ⟨.stop s.y (correction s I),16⟩
  | .gap e :: ps =>
    let t := arrangeJobs s I Z ps
    ⟨.gap (Carve.Band.Boundary.slot s.p s.x s.y s.β e) t.out,t.work+16⟩
  | .win x u rs :: ps =>
    let groups := prepareGroups I s.g s.D s.H Z u
    let t := arrangeJobs s I Z ps
    ⟨.win x groups.out u.links rs (some s.p) t.out,t.work+groups.work+16⟩

theorem arrange_eq (s : Settings V) (I : Instance V) (w : Guess V) :
    (arrangeJobs s I w.anchors w.steps).out = board s I w := by
  rcases w with ⟨Z,S,ps⟩
  simp only [board]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [arrangeJobs,layout,groups_eq,ih]

def arrangeCost (D H M : Nat) := 16+M*(groupWork D H M+16)

theorem arrange_le (s : Settings V) (I : Instance V) (Z : List V)
    (ok : ∀ p ∈ ps, Short M p) :
    (arrangeJobs s I Z ps).work ≤ 16+ps.length*(groupWork s.D s.H M+16) := by
  induction ps with
  | nil => simp [arrangeJobs]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    specialize ih b
    rw [List.length_cons,Nat.succ_mul ps.length]
    cases p with
    | gap e => simp only [arrangeJobs]; omega
    | win x u rs =>
      have h := groups_le I s.g s.D s.H Z u a.1 a.2.1
      simp only [arrangeJobs]
      omega

theorem layout_le (s : Settings V) (I : Instance V) (ok : Bounded M U w) :
    (arrangeJobs s I w.anchors w.steps).work ≤ arrangeCost s.D s.H M :=
  Nat.le_trans (arrange_le s I w.anchors ok.2.2.2)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ok.2.2.1) _)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
