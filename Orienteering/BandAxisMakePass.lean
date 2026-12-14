import Orienteering.BandAxisRawScan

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


def roundUp (u v : Rat) : Nat → Result Nat
  | 0 => ⟨0,1⟩
  | k+1 =>
    if v ≤ (k:Rat)*u then
      let t := roundUp u v k
      ⟨t.out,t.work+6⟩
    else ⟨k+1,6⟩

theorem round_eq (u v : Rat) (n : Nat) :
    (roundUp u v n).out = Grid.up u v n ∧ (roundUp u v n).work ≤ 1+6*n := by
  induction n with
  | zero => simp [roundUp,Grid.up]
  | succ n ih =>
    rw [roundUp,Grid.up]
    split <;> simp [ih.1] <;> omega

def makePass (n : Nat) (h : Rat) : List (DP.Arc V) → Result (List (DP.Arc V))
  | [] => ⟨[],1⟩
  | e::es =>
    let t := makePass n h es
    if e.cost ≤ Program.limit n h then
      let u := roundUp (Program.tick n h) e.cost (Program.columns n)
      ⟨{e with units := u.out}::t.out,u.work+t.work+12⟩
    else ⟨t.out,t.work+8⟩

omit [DecidableEq V] in
theorem reduce_spec (n : Nat) (h : Rat) (es : List (DP.Arc V)) :
    (makePass n h es).out =
      (es.filter (fun e => decide (e.cost ≤ Program.limit n h))).map (Program.rounded n h) ∧
    (makePass n h es).work ≤ 1+es.length*(13+6*Program.columns n) := by
  induction es with
  | nil => simp [makePass]
  | cons e es ih =>
    have k := round_eq (Program.tick n h) e.cost (Program.columns n)
    rw [makePass,List.length_cons,Nat.succ_mul es.length]
    by_cases yes : e.cost ≤ Program.limit n h
    · simp [yes,ih.1,k.1,Program.rounded]
      omega
    simp [yes,ih.1]
    omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
