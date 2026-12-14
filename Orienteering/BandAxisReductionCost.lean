import Orienteering.BandAxisFromPivots
import Orienteering.BandAxisInnerBoard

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


variable {src : Source V} {s : Calibration.Choice}


def outsideWork (s : Calibration.Choice) (N q : Nat) :=
  terminalCost s N + N*2*generateCost N (networkCap s N) q

theorem outside_work_poly (s : Calibration.Choice) {f : Nat → Nat} (p : Poly f) :
    Poly fun N => outsideWork s N (f N) :=
  (terminal_poly s).plus ((input.times (constant 2)).times (generate_poly (network_poly s) p))

theorem pay_bound (I : Instance V) (src : Source V) (a b : V) (B : Rat)
    (same : generated src = Calibration.builder s I)
    (each : ∀ x y, x ≠ y → ∀ R ∈ Grid.radii I, (src x y R).work ≤ q) :
    (pay I src a b B).work ≤ outsideWork s I.vertices.length q := by
  rw [(pay_eq I src a b B same).2]
  refine Nat.add_le_add (terminal_bound s I a b B)
    (Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I a b)))
  intro z mem
  have ne : z.1 ≠ z.2 := by
    obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp mem
    obtain ⟨vx,vy⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact vx.symm
    exact vy
  apply generate_le
  intro R m
  refine ⟨each _ _ ne R m,?_⟩
  change (generated src z.1 z.2 R).arcs.length ≤ _
  rw [same]
  exact (builder_size s I z.1 z.2 ne R m).2.1

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
