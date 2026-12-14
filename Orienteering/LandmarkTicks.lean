import Orienteering.LandmarkGuesses

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)


namespace Config

def factor (c : Config) (N : Nat) := precisionFactor N (allBound c.n c.k N) + 1
def ticks (c : Config) (N : Nat) := 12*(N+1)*c.factor N
def step (c : Config) (N : Nat) := c.width / (c.factor N:Rat)

def jobs (c : Config) (I : Instance V) [DecidableEq V] (x y : V) :=
  (guesses I c.k).map fun g => g.priceJob c I x y

def walks (c : Config) (I : Instance V) [DecidableEq V] (x y : V) :=
  (guesses I c.k).flatMap fun g => g.paths c I x y (c.jobs I x y)
    (extent I c.width) (c.step I.vertices.length) (c.ticks I.vertices.length)

theorem step_eq (c : Config) (N : Nat) : (c.factor N:Rat)*c.step N = c.width := by
  rw [step,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)))

theorem step_nn (wp : 0 < c.width) (N : Nat) : 0 ≤ c.step N := by
  apply Rat.le_of_lt
  apply Rat.not_le.mp
  intro hn
  have h := Rat.mul_le_mul_of_nonneg_left hn (Rat.natCast_nonneg (a := c.factor N))
  rw [step_eq,Rat.mul_zero] at h
  grind

theorem fine (wp : 0 < c.width) (N : Nat) :
    (precisionFactor N (allBound c.n c.k N):Rat)*c.step N ≤ c.width := by
  have eq := c.step_eq N
  rw [factor,Rat.natCast_add,Rat.add_mul] at eq
  have := step_nn wp N
  grind

omit [DecidableEq V] in
theorem cover (c : Config) (I : Instance V) :
    (c.ticks I.vertices.length:Rat) * c.step I.vertices.length = extent I c.width := by
  rw [ticks,Rat.natCast_mul,Rat.mul_assoc,step_eq,Rat.natCast_mul]
  rfl

theorem mesh_for (wp : 0 < c.width) (mem : g ∈ guesses I c.k) (x y : V) :
    Mesh (g.data c I x) (g.taskOf c x y) (c.jobs I x y) (extent I c.width)
      (c.step I.vertices.length) (c.ticks I.vertices.length) := by
  have nn := step_nn wp I.vertices.length
  refine ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,nn,by rw [c.cover I]; exact Rat.le_refl,?_⟩
  have le : 0 ≤ extent I c.width := by
    rw [← c.cover I]
    exact Rat.mul_nonneg Rat.natCast_nonneg nn
  exact focused_ball I x _ le (fun _ h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

open Poly

theorem ticks_poly (c : Config) : Poly c.ticks :=
  ((constant 12).times (input.plus (constant 1))).times
    ((precision_poly (all_poly c.n c.k)).plus (constant 1))

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
