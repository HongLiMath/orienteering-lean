import Orienteering.CarveEntries

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}


open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

open Poly

def trialBound (d N : Nat) :=
  let n := subdivisions d
  N*N * (listBound (nodes n N) (sampleQuota d+1) *
    (listBound (nodes n N) (32*s.samples+1) * countBound s.maximum (nodes n N)))

theorem trial_poly (d : Nat) : Poly (s.trialBound d) := by
  have h := node_poly (subdivisions d)
  exact (input.times input).times ((Refine.list_poly h _).times
    ((Refine.list_poly h _).times (composed (count_poly s.maximum) h)))

omit [DecidableEq V] in
theorem trial_count (I : Instance V) (d : Nat) :
    (s.trials I d).length ≤ s.trialBound d I.vertices.length := by
  let n := subdivisions d
  have bound (k : Nat) :
      (Refine.samples I n k).length ≤ listBound (nodes n I.vertices.length) (k+1) := by
    have h := words_size (Refine.all I n) (k+1)
    rw [all_length] at h
    exact h
  unfold trials trialBound
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.le_of_eq (pairs_size I.vertices I.vertices))
    (Nat.mul_le_mul (bound (sampleQuota d)) (Nat.mul_le_mul (bound (32*s.samples))
      (subdivided_count I n s.maximum))))
  apply flat_size
  intro _ _
  apply flat_size
  intro _ _
  apply flat_size
  intro _ _
  rw [List.length_map]
  exact Nat.le_refl _

omit [DecidableEq V] in
theorem uniform_trials :
    ∃ C k : Nat, ∀ (V : Type) (I : Instance V),
      (s.trials I s.fineDepth).length ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := s.trial_poly s.fineDepth
  exact ⟨C,k,fun _ I => Nat.le_trans (s.trial_count I _) (h _)⟩

end Scales

end Orienteering.Discount.Carve
