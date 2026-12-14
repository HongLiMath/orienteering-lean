import Orienteering.BandAxisComputePorts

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


/-- Each tested radius uses the sizes of two balls. We charge all
radii in the search range, even after the first successful test. -/
def balls (I : Instance V) (h : Rat) (D L : Nat) : Nat → List V → Result (List (List V))
  | 0, _ | _+1, [] => ⟨[],1⟩
  | n+1, x::xs =>
    let i := Carve.pick I h x (x::xs) D L
    let ys := Carve.outside I h x (x::xs) (i+1)
    let r := balls I h D L n ys
    ⟨Carve.ball I h x (x::xs) i :: r.out,r.work+32*(Carve.layers D L+1)*((x::xs).length+1)⟩

def ballWork (D L M : Nat) := 32*(Carve.layers D L+1)*(M+1)

omit [DecidableEq V] in
theorem balls_eq (I : Instance V) (h : Rat) (D L n : Nat) (xs : List V) :
    (balls I h D L n xs).out = Carve.pack I h D L n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [balls,Carve.pack,ih]

omit [DecidableEq V] in
theorem balls_le (I : Instance V) (h : Rat) (D L n : Nat) (ok : xs.length ≤ M) :
    (balls I h D L n xs).work ≤ 1+n*ballWork D L M ∧
      ∀ c ∈ (balls I h D L n xs).out, c.length ≤ M := by
  induction n generalizing xs with
  | zero => simp [balls]
  | succ n ih =>
    cases xs with
    | nil => simp [balls]
    | cons x xs =>
      let i := Carve.pick I h x (x::xs) D L
      have sub : (Carve.outside I h x (x::xs) (i+1)).length ≤ M :=
        Nat.le_trans (List.length_filter_le ..) ok
      obtain ⟨le,small⟩ := ih sub
      rw [balls,Nat.succ_mul n,← Nat.add_assoc]
      refine ⟨Nat.add_le_add le (Nat.mul_le_mul_left _ (Nat.add_le_add_right ok 1)),?_⟩
      exact List.forall_mem_cons.mpr ⟨Nat.le_trans (List.length_filter_le ..) ok,small⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
