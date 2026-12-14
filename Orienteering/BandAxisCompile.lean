import Orienteering.BandAxisMakePass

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


def replicatePass (es : List (DP.Arc V)) : Nat → Result (List (DP.Arc V))
  | 0 => ⟨[],1⟩
  | t+1 =>
    let p := replicatePass es t
    ⟨p.out ++ es,p.work+2*p.out.length+4⟩

omit [DecidableEq V] in
theorem copies_eq (es : List (DP.Arc V)) (n : Nat) :
    (replicatePass es n).out = Grid.passes es n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicatePass,Grid.passes]; exact congrArg (· ++ es) ih

omit [DecidableEq V] in
theorem copies_le (es : List (DP.Arc V)) (le : es.length ≤ k) (cnt : n ≤ m) :
    (replicatePass es n).work ≤ 1+n*(2*(m*k)+4) := by
  induction n with
  | zero => simp [replicatePass]
  | succ n ih =>
    have small := Nat.le_of_succ_le cnt
    specialize ih small
    have prod := Nat.mul_le_mul small le
    rw [replicatePass,Nat.succ_mul n]
    dsimp only
    rw [copies_eq,Grid.passes_size]
    omega

def compile (net : Program.Network V) (n : Nat) (h : Rat) :=
  let t := makePass n h net.arcs
  let p := replicatePass t.out (2*n)
  (⟨⟨net.sink,Program.columns n,Program.tick n h,0,p.out⟩,
    t.work+p.work+12⟩ : Result (DP.Graph V))

def compileCost (n k : Nat) :=
  1+k*(13+6*Program.columns n) + (1+2*n*(2*(2*n*k)+4))+12

omit [DecidableEq V] in
theorem compile_eq (net : Program.Network V) (n : Nat) (h : Rat) :
    (compile net n h).out = Program.compile net n h := by
  simp only [compile,copies_eq,(reduce_spec ..).1,Program.compile,Program.pass]

omit [DecidableEq V] in
theorem compile_le (h : net.arcs.length ≤ k) (n : Nat) (R : Rat) :
    (compile net n R).work ≤ compileCost n k := by
  obtain ⟨eq,le⟩ := reduce_spec n R net.arcs
  have cnt : (makePass n R net.arcs).out.length ≤ k := by
    rw [eq,List.length_map]; exact Nat.le_trans (List.length_filter_le ..) h
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.le_trans le (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))
    (copies_le _ cnt (Nat.le_refl _))) _

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
