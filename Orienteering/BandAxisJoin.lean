import Orienteering.BandAxisGuess

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {gs hs : List (Group V)} {as' bs' : Group V → Pairs V}
    {ds : Pairs V} {d₀ : Layout V}

/-- These paths witness feasibility in the analysis. They are absent
from the calls to the flow solver. -/
structure Served (I : Instance V) (A : V → Bool) (Z : List V) (g κ α : Rat) (n : Nat)
    (gs : List (Group V)) (es : Pairs V) (walks : Group V → Pairs V) : Prop where
  loc : ∀ j ∈ gs, Local I A Z κ α j
  apart : Batch.Disjoint gs
  skip : ∀ j ∈ gs, ∀ v ∈ Z, ¬ j.zone.vet v
  comp : Batch.applies gs walks n
  margin : Batch.Margin I gs walks Z (2*g)
  inside : Batch.Contained (gs.flatMap walks) es

omit [DecidableEq V] in
theorem Served.empty (I : Instance V) (A : V → Bool) (Z : List V) (g κ α : Rat) (n : Nat) :
    Served I A Z g κ α n [] [] (fun _ => []) := by
  refine ⟨by simp,by simp [Batch.Disjoint],by simp,by simp [Batch.applies],?_,?_⟩
  · constructor <;> simp
  exact fun _ _ _ => Rat.le_refl

omit [DecidableEq V] in
theorem no_repeat (served : Served I A anchors g κ α n gs es as')
    (apart : ∀ u ∈ gs, ∀ v ∈ hs, Batch.Apart u v) :
    ∀ j ∈ hs, j ∉ gs := by
  intro job m mem
  have live := (served.loc job mem).nonempty
  obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil job.qs live
  have inside := (served.loc job mem).terms e h
  have atStart := ((Bool.and_eq_true _ _).mp inside.2.2.2).1
  exact apart _ mem _ m _ atStart atStart

omit [DecidableEq V] in
theorem agree_flat (same : ∀ j ∈ gs, as' j = bs' j) :
    gs.flatMap as' = gs.flatMap bs' := by
  induction gs with
  | nil => rfl
  | cons j gs ih =>
    obtain ⟨eq,h⟩ := List.forall_mem_cons.mp same
    rw [List.flatMap_cons,List.flatMap_cons,eq,ih h]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
