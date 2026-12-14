import Orienteering.CarveRetain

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
variable {E q d : Nat} {R : Rat} {vs : List V}
section
variable {slots : Nat} (s : Scales slots (variationFactor q) E)


def library (I : Instance V) (a : V) (R : Rat) (x y : V) :=
  (s.trials I s.fineDepth).flatMap fun e =>
    if e.x = .inl x ∧ e.y = .inl y then (s.retainedPaths I a R e).map (tidy x y)
    else []

def listBound (N : Nat) := s.trialBound s.fineDepth N * s.outputBound N

theorem list_poly : Poly s.listBound :=
  Poly.times (f:=s.trialBound s.fineDepth) (g:=s.outputBound)
    (s.trial_poly s.fineDepth) s.output_poly

theorem list_count (I : Instance V) (a₀ x y : V) (R : Rat) :
    (s.library I a₀ R x y).length ≤ s.listBound I.vertices.length := by
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul (s.trial_count I s.fineDepth) (Nat.le_refl _))
  intro e _
  split
  · rw [List.length_map]; exact s.retained_count ..
  exact Nat.zero_le _

theorem list_short (I : Instance V) (a₀ x y : V) (R : Rat)
    (w : List V) (m : w ∈ s.library I a₀ R x y) : Proper x y w ∧ w.length ≤ I.vertices.length := by
  obtain ⟨e,_,mem⟩ := List.mem_flatMap.mp m
  split at mem
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    have h := tidy_proper x y z
    exact ⟨h,nodup_length h.1 (fun {v} _ => I.complete v)⟩
  cases mem

theorem uniform_lists :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a₀ x y : V) (R : Rat),
      (s.library I a₀ R x y).length ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := s.list_poly
  exact ⟨C,k,fun _ _ I a x y R => Nat.le_trans (s.list_count I a x y R) (h _)⟩

end

variable (s : Scales 3 (variationFactor q) E)
theorem find_window (wide : 2 ≤ q) (ep : 256 ≤ E)
    (nd : vs.Nodup) (hi : Grid.Maximum I a₀ (Grid.pairs vs) R)
    (light : AllLight I a₀ R q s.fineDepth vs) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧
      ∃ w ∈ s.library I a₀ R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - R/4 := by
  obtain ⟨e,me,x,y,xs,sub,l,r,h⟩ :=
    s.localized_trial wide s.deep (show 0 < E by omega) nd hi light
  obtain ⟨w,m,re,le⟩ := s.retained ep (Grid.Maximum.guessed I hi).2 me l r h
  refine ⟨x,y,xs,sub,tidy x y w,List.mem_flatMap.mpr ⟨e,me,?_⟩,
    Rat.le_trans re (tidy_reward ..),Rat.le_trans (shortcut_length I _ _ (tidy_sublist ..)) le⟩
  simp only [if_pos (And.intro l r)]
  exact List.mem_map.mpr ⟨w,m,rfl⟩

end Scales

end Orienteering.Discount.Carve
