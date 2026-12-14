import Orienteering.LandmarkSamples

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

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}

open Accuracy (times stepSize rounds)


theorem Guess.job_count (g : Guess V) (c : Config) (I : Instance V) (a x y : V) (R : Rat) (m : Nat) :
    Size (g.coreJobs c I a x y R) m (tableSize I.vertices.length m) := by
  constructor
  · simp [Guess.coreJobs,tableSize]
  · unfold tableSize; omega
  intro j h
  simp only [Guess.coreJobs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;>
    change I.vertices.length ≤ I.vertices.length+m+2 <;> omega

theorem Guess.flag_count (g : Guess V) (c : Config) (I : Instance V) (a x y : V) (R : Rat) :
    (g.flags c I a x y R).length ≤ flagBound I.vertices.length (c.ticks I.vertices.length) := by
  refine Nat.le_trans (Cuts.catalog_size ..) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    (grid_count (g.job_count c I a x y R _) _ _))

namespace Config

def newPorts (c : Config) (N : Nat) :=
  N*(N*(guessCount N c.k * (flagBound N (c.ticks N) * (N*N))))
def portCount (c : Config) (N : Nat) :=
  Strip.space N + (c.newPorts N + portsBound N (times N))
def localCount (c : Config) (N : Nat) :=
  (c.portCount N+2)*((c.portCount N+2)*N)

def wholeBook (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat) :=
  (c.draft I a b R).makeBook I a b

theorem new_count (c : Config) (I : Instance V) (a : V) (R : Rat) :
    (c.cutStates I a R).length ≤ c.newPorts I.vertices.length := by
  apply flat_size
  intro x _
  apply flat_size
  intro y _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (guesses_bound I c.k))
  intro g _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (g.flag_count c I a x y R))
  intro f _
  apply flat_size
  intro i _
  simp

theorem port_count (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    (c.wholeBook I a b R).ports.length ≤ c.portCount I.vertices.length := by
  let d := c.draft I a b R
  have sz := (prepare_size I a b d.extraPorts d.extraWalks d.queries d.limit d.mesh d.times).1
  refine Nat.le_trans sz (Nat.add_le_add_left ?_ _)
  change (c.cutStates I a R ++ cutPorts I a R (extent I R) (stepSize I R)
    (times I.vertices.length)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (c.new_count I a R) (ports_count ..)

theorem local_count (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    let p := (c.wholeBook I a b R).ports
    (p.length+2)*((p.length+2)*I.vertices.length) ≤ c.localCount I.vertices.length := by
  have le := Nat.add_le_add_right (c.port_count I a b R) 2
  exact Nat.mul_le_mul le (Nat.mul_le_mul_right _ le)

open Poly

theorem new_poly (c : Config) : Poly c.newPorts := by
  have t := (input.plus c.ticks_poly).plus (constant 2)
  have f : Poly (fun n => flagBound n (c.ticks n)) :=
    ((constant 2).times (composed grid_poly t)).times ((c.ticks_poly.plus (constant 1)).times input)
  exact input.times (input.times ((guess_poly c.k).times (f.times Poly.square)))

theorem port_poly (c : Config) : Poly c.portCount :=
  Poly.space.plus (c.new_poly.plus (input.times (input.times (flag_poly.times Poly.square))))

theorem local_poly (c : Config) : Poly c.localCount := by
  have p := c.port_poly.plus (constant 2)
  exact p.times (p.times input)

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
