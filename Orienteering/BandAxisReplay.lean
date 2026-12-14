import Orienteering.BandAxisSinkCost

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

variable {draft : Draft (Node V m)} {lo hi : Strip.State V} {s : Calibration.Choice}

variable {inner : Program.Network (Node V m)} {labels : DP.Labels (Node V m)}


/-- Distances are table lookups. We allow a full scan of the ports
for either endpoint, even if the labels are stored in an array. -/
def reprice (I : Instance V) (a : V) (L : DP.Labels V)
    (net : Program.Network V) (i j : Nat) :=
  let t := Meter.walk (fun e =>
    ⟨RouteTable.shift I a L net.sink i j e,40+8*net.sink⟩) net.arcs
  (⟨⟨net.sink+2,t.out⟩,t.work+4⟩ : Result (Program.Network V))

def project (p : DP.Entry (Node V m)) :=
  (⟨p.path.filterMap Refine.restore,6*p.path.length+2⟩ : Result (List V))

def replay (I : Instance V) (a : V) (L : DP.Labels (Node V m))
    (net : Program.Network (Node V m)) (i j n : Nat) (R : Rat) :=
  let a₁ := reprice (subdivide I m) (.inl a) L net i j
  let a₂ := compiledSink a₁.out n R
  let a₃ := Meter.walk project a₂.out
  (⟨a₃.out,a₁.work+a₂.work+a₃.work+6⟩ : Result _)

omit [DecidableEq V] in
theorem reprice_eq (I : Instance V) (a : V) (L : DP.Labels V)
    (net : Program.Network V) (i j : Nat) :
    (reprice I a L net i j).out = RouteTable.between I a L net i j := by
  simp only [reprice,Meter.walk_out,RouteTable.between]

omit [DecidableEq V] in
theorem replay_eq (I : Instance V) (a : V) (L : DP.Labels (Node V m))
    (net : Program.Network (Node V m)) (i j n : Nat) (R : Rat) :
    (replay I a L net i j n R).out = RouteTable.originalWalks I a L net i j n R := by
  simp only [replay,Meter.walk_out,reprice_eq,compiled_eq,project,RouteTable.originalWalks,
    RouteTable.rows]

def repriceCost (k : Nat) := k*(40+8*k+2)+1+4
def replayCost (k n : Nat) := repriceCost k + tableCost (k+2) n +
  ((Program.columns n+1)*(6*pathSize (k+2) n+2+2)+1)+6

omit [DecidableEq V] in
theorem reprice_le (h : FitsSize net k) (I : Instance V) (a : V) (L : DP.Labels V)
    (i j : Nat) : (reprice I a L net i j).work ≤ repriceCost k := by
  refine Nat.add_le_add_right (Nat.le_trans (Meter.walk_work _ _ (m:=40+8*k) ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.arcs) _)) _
  exact fun _ _ => Nat.add_le_add_left (Nat.mul_le_mul_left 8 h.sink) _

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
