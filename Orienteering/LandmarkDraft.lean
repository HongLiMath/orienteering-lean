import Orienteering.LandmarkDichotomy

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


namespace Config

def cutStates (c : Config) (I : Instance V) [DecidableEq V] (a : V) (R : Rat) :=
  I.vertices.flatMap fun x => I.vertices.flatMap fun y =>
    (guesses I c.k).flatMap fun g => (g.flags c I a x y R).flatMap fun f =>
      I.vertices.flatMap fun i => I.vertices.map fun j =>
        Port.mk j (Cuts.front I a R f i j)

def fixedAt (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat)
    (ports : List (Loops.Port V)) :=
  let B := labels I a b ports
  let ids := List.range (ports.length+2)
  ids.flatMap fun i => ids.flatMap fun j => I.vertices.flatMap fun y =>
    let J := localRewards I a (B.vertex i) y R (B.past i) (B.past j)
    (c.walks J (B.vertex i) y).map fun o => (⟨i,j,.walk y o⟩ : Loops.Proposal V)

/-- Core cuts are enumerated before their neighboring states are known.
Only after the state list is fixed do we assign rewards to the interval walks. -/
def draft (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat) :=
  let d := withFields I a b R (withScale I R (c.cutStates I a R) [] [])
  { d with extraWalks := c.fixedAt I a b R (borders I a b ++ d.extraPorts) }

end Config

structure Equipped (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (R : Rat)
    (book : Book V) : Prop where
  ordinary : Loops.Ready I a b book R
  scale : Accuracy.Scaled I R book
  cuts : c.cutStates I a R ⊆ book.ports
  fixed : c.fixedAt I a b R book.ports ⊆ book.fixed

theorem Config.equipped (c : Config) (I : Instance V) (a b : V) (pos : 0 < R) :
    Equipped c I a b R ((c.draft I a b R).makeBook I a b) := by
  have q := fields_ready I a b R (withScale I R (c.cutStates I a R) [] [])
    (fun _ m => False.elim (List.not_mem_nil m))
  refine ⟨⟨q.cap,q.cuts,q.fields,?_⟩,⟨pos,rfl,rfl,rfl⟩,?_,?_⟩
  · exact fun _ h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))
  · exact fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  exact fun _ h => List.mem_append.mpr (.inr h)

variable (all : Equipped c I a z' R book)

include all in
theorem Equipped.position (gmem : g ∈ guesses I c.k) (m : f ∈ g.flags c I a x y R) (i j : V) :
    ∃ k, k ≤ book.ports.length + 1 ∧ book.node I a z' k = j ∧
      (book.states I a z').past k = Cuts.front I a R f i j := by
  have mem : Port.mk j (Cuts.front I a R f i j) ∈ book.ports :=
    all.cuts (List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_flatMap.mpr ⟨y,I.complete y,
      List.mem_flatMap.mpr ⟨g,gmem,List.mem_flatMap.mpr ⟨f,m,List.mem_flatMap.mpr
        ⟨i,I.complete i,List.mem_map.mpr ⟨j,I.complete j,rfl⟩⟩⟩⟩⟩⟩)
  obtain ⟨k,le,eq⟩ := port_position I a z' mem
  exact ⟨k,le,congrArg Port.vertex eq,congrArg Port.past eq⟩

include all in
theorem Equipped.fixed_walk (ad : Assigned I a z' book i₀ i₁ x vs)
    (mem : o ∈ c.walks (localRewards I a x y R ((book.states I a z').past i₀)
      ((book.states I a z').past i₁)) x y) :
    (⟨i₀,i₁,.walk y o⟩ : Loops.Proposal V) ∈ book.fixed := by
  have := ad.left
  have := ad.right
  rw [← ad.start] at mem
  exact all.fixed (List.mem_flatMap.mpr ⟨i₀,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨i₁,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨y,I.complete y,List.mem_map.mpr ⟨o,mem,rfl⟩⟩⟩⟩)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
