import Orienteering.BandSearchParts

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

structure Guess (V : Type) where
  anchors : List V
  fine : List V
  steps : List (Part V)

def guesses (I : Instance V) (M U : Nat) :=
  let ps := words (parts I M) M
  (words I.vertices M).flatMap fun Z =>
    (words I.vertices U).flatMap fun S => ps.map (Guess.mk Z S)

variable {w : Guess V}

def Bounded (M U : Nat) (w : Guess V) :=
  w.anchors.length ≤ M ∧ w.fine.length ≤ U ∧
    w.steps.length ≤ M ∧ ∀ p ∈ w.steps, Short M p

theorem uses {X : Type} {ds xs : List X} (h : xs ∈ words ds n) : xs ⊆ ds := by
  induction n generalizing xs with
  | zero => simp [words] at h; simp [h]
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | m
    · simp
    obtain ⟨x,mx,hx⟩ := List.mem_flatMap.mp m
    obtain ⟨ys,my,rfl⟩ := List.mem_map.mp hx
    exact List.cons_subset.mpr ⟨mx,ih my⟩

omit [DecidableEq V] in
theorem guess_mem (I : Instance V) :
    w ∈ guesses I M U ↔ Bounded M U w := by
  constructor
  · intro m
    obtain ⟨Z,mz,n⟩ := List.mem_flatMap.mp m
    obtain ⟨S,ms,h⟩ := List.mem_flatMap.mp n
    obtain ⟨ps,mp,rfl⟩ := List.mem_map.mp h
    exact ⟨Landmark.word_length mz,Landmark.word_length ms,Landmark.word_length mp,
      fun p m => (alphabet I M p).mp (uses mp m)⟩
  rintro ⟨sz,ns,np,items⟩
  refine List.mem_flatMap.mpr ⟨_,word_mem _ _ _ I.complete sz,
    List.mem_flatMap.mpr ⟨_,word_mem _ _ _ I.complete ns,
      List.mem_map.mpr ⟨w.steps,?_,rfl⟩⟩⟩
  exact Carve.Band.enumerated _ _ _ (fun p m => (alphabet I M p).mpr (items p m)) np

def layout (I : Instance V) (g : Rat) (D H : Nat) (Z : List V)
    (gap : V × V → Gap.Slot V) (y : V) (p : V → Rat) (offset : Rat) : List (Part V) → Layout V
  | [] => .stop y offset
  | .gap ends :: ps => .gap (gap ends) (layout I g D H Z gap y p offset ps)
  | .win x plan ds :: ps =>
      .win x (plan.groups I g D H Z) plan.links ds (some p) (layout I g D H Z gap y p offset ps)

def Guess.fixed (w : Guess V) := Carve.active w.anchors w.fine

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
