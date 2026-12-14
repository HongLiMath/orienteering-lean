import Orienteering.LandmarkRecover
import Orienteering.SeriesFieldPoly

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

def order (c : Config) (N : Nat) := guessCount N c.k + c.ticks N + N

theorem job_size (c : Config) (I : Instance V) (x y : V) :
    Size (c.jobs I x y) (c.ticks I.vertices.length) (c.order I.vertices.length) := by
  unfold order
  refine ⟨?_,by omega,?_⟩
  · rw [jobs,List.length_map]
    have := guesses_bound I c.k
    omega
  intro j mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_add_left _ _

def walkCount (c : Config) (N : Nat) :=
  guessCount N c.k * (gridCount (c.order N) * perPair N (c.ticks N) (allBound c.n c.k N))

theorem walk_count (wp : 0 < c.width) (I : Instance V) (x y : V) :
    (c.walks I x y).length ≤ c.walkCount I.vertices.length := by
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (guesses_bound I c.k))
  intro g mem
  rw [Guess.paths,List.length_map]
  have sz := count_rows mem (Rat.le_of_lt wp) x y
  exact Nat.le_trans (sz.full (mesh_for wp mem x y)).1
    (Nat.mul_le_mul_right _ (grid_count (c.job_size I x y) _ _))

open Poly

theorem guess_poly (k : Nat) : Poly fun N => guessCount N k :=
  input.times (input.times ((Refine.list_poly input 418).times (Refine.list_poly input (2*k+1))))

theorem order_poly (c : Config) : Poly c.order :=
  ((guess_poly c.k).plus c.ticks_poly).plus input

theorem walk_poly (c : Config) : Poly c.walkCount :=
  (guess_poly c.k).times ((composed grid_poly c.order_poly).times
    (per_poly c.ticks_poly c.n c.k))

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
