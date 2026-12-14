import Orienteering.BandAxisReplayCost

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


variable {X Y : Type}

def collect (f : X → Result (List Y)) : List X → Result (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let row := f x
    let tail := collect f xs
    ⟨row.out++tail.out,row.work+2*row.out.length+6+tail.work⟩

theorem collect_out (f : X → Result (List Y)) (xs : List X) :
    (collect f xs).out = xs.flatMap (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect,List.flatMap_cons,ih]

structure Fits (z : Result (List Y)) (k : Nat) : Prop where
  work : z.work ≤ k
  size : z.out.length ≤ k

def repeated (m k : Nat) := m*(k+2*k+6)+1

theorem fits_collect {f : X → Result (List Y)} {xs : List X} (num : xs.length ≤ m)
    (h : ∀ x ∈ xs, Fits (f x) k) : Fits (collect f xs) (repeated m k) := by
  have len : (collect f xs).out.length ≤ m*k := by
    rw [collect_out]
    exact Nat.le_trans (flat_bound (fun x m => (h x m).size)) (Nat.mul_le_mul_right _ num)
  have more := Nat.mul_le_mul_left m (show k ≤ k+2*k+6 by omega)
  refine ⟨?_,by unfold repeated; omega⟩
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ num) 1)
  clear len more num
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    obtain ⟨⟨a,b⟩,sub⟩ := List.forall_mem_cons.mp h
    specialize ih sub
    rw [collect,List.length_cons,Nat.succ_mul xs.length]
    dsimp only
    omega

theorem repeated_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n => repeated (f n) (g n)) :=
  (a.times ((b.plus ((constant 2).times b)).plus (constant 6))).plus (constant 1)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
