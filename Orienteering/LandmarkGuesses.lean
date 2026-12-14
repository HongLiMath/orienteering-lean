import Orienteering.LandmarkInsert
import Orienteering.LandmarkPrepared
import Orienteering.SeriesPlainQuery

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

structure Guess (V : Type) where
  u : V
  v : V
  points : List V
  marks : List V

def guesses (I : Instance V) (k : Nat) :=
  I.vertices.flatMap fun u =>
    I.vertices.flatMap fun v =>
      (words I.vertices 418).flatMap fun ps =>
        (Refine.landmarks I k).map fun marks => (⟨u,v,ps,marks⟩ : Guess V)

def guessCount (N k : Nat) := N*(N*(Refine.listBound N 418 * Refine.listBound N (2*k+1)))

variable {g : Guess V}

omit [DecidableEq V] in
theorem guessed : g ∈ guesses I k ↔
    g.points ∈ words I.vertices 418 ∧ g.marks ∈ Refine.landmarks I k := by
  constructor
  · intro mem
    obtain ⟨u,_,a⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,_,b⟩ := List.mem_flatMap.mp a
    obtain ⟨ps,mp,c⟩ := List.mem_flatMap.mp b
    obtain ⟨ys,my,rfl⟩ := List.mem_map.mp c
    exact ⟨mp,my⟩
  rintro ⟨mp,my⟩
  exact List.mem_flatMap.mpr ⟨g.u,I.complete _,List.mem_flatMap.mpr ⟨g.v,I.complete _,
    List.mem_flatMap.mpr ⟨_,mp,List.mem_map.mpr ⟨_,my,rfl⟩⟩⟩⟩

omit [DecidableEq V] in
theorem guesses_bound (I : Instance V) (k : Nat) :
    (guesses I k).length ≤ guessCount I.vertices.length k := by
  refine flat_bound (fun u _ => flat_bound (fun v _ => ?_))
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (Refine.words_size I.vertices 418))
  intro ps _
  rw [List.length_map]
  exact Refine.words_size I.vertices _

structure Config where
  width : Rat
  idx : Nat
  n : Nat
  k : Nat

namespace Guess
def data (g : Guess V) (c : Config) (I : Instance V) (x : V) :=
  screen I x g.u c.width g.points

def taskOf (g : Guess V) [DecidableEq V] (c : Config) (x y : V) :=
  runTask x x y 0 1 (terminals x y) g.u g.v g.marks c.width c.idx c.n c.k

def priceJob (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (x y : V) :=
  job (g.data c I x) (g.taskOf c x y).activeSet

def recover (g : Guess V) (c : Config) (I : Instance V) (x : V) :=
  back x (filterAt I x g.u c.width g.points)

def paths (g : Guess V) [DecidableEq V] (c : Config) (I : Instance V) (x y : V)
    (js : List Job) (limit η : Rat) (m : Nat) :=
  ((g.taskOf c x y).all (g.data c I x) js limit η m).map fun e =>
    e.emit.tail.filterMap (g.recover c I x)

end Guess

variable {c : Config}

theorem count_rows (mem : g ∈ guesses I c.k) (wp : 0 ≤ c.width) (x y : V) :
    Counts (g.data c I x) (g.taskOf c x y) (allBound c.n c.k I.vertices.length) :=
  fun _ pos => rows_count (A := terminals x y) (by simp [terminals]) pos wp _
    (guessed.mp mem).1 g.u g.v g.marks c.n c.k

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
