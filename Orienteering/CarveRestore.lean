import Orienteering.CarveEntries
import Orienteering.RefineReturn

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


variable {J : Instance V}

omit [DecidableEq V] in
theorem same_length (eq : Agrees I J (route x y xs)) : length J x y xs = length I x y xs := by
  induction xs generalizing x with
  | nil => exact eq _ (.head _) _ (by simp [route])
  | cons z xs ih =>
    have l := eq _ (.head _) z (by simp [route])
    have rest : Agrees I J (route z y xs) :=
      fun u mu v mv => eq u (.tail x mu) v (.tail x mv)
    rw [length,length,l,ih rest]

theorem same_reward (vs : J.vertices = I.vertices) (eq : ∀ z ∈ route x y xs, J.w z = I.w z) :
    reward J x y xs = reward I x y xs := by
  unfold reward value
  rw [vs]
  generalize I.vertices = us
  induction us with
  | nil => rfl
  | cons v us ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases h : v ∈ route x y xs
    · rw [eq v h]
    rw [if_neg h,if_neg h]

omit [DecidableEq V] in
theorem back_length (p : V → V) (dist : ∀ u v, I.d (p u) (p v) ≤ J.d u v) (x y : V)
    (xs : List V) : length I (p x) (p y) (xs.map p) ≤ length J x y xs := by
  induction xs generalizing x with
  | nil => exact dist x y
  | cons z xs ih =>
    rw [List.map_cons,length,length]
    have := dist x z
    have := ih z
    grind

theorem back_reward (p : V → V) (vs : J.vertices = I.vertices)
    (paid : ∀ v, 0 < J.w v → p v = v ∧ J.w v = I.w v) (x y : V) (xs : List V) :
    reward J x y xs ≤ reward I (p x) (p y) (xs.map p) := by
  have eq : route (p x) (p y) (xs.map p) = (route x y xs).map p := by simp [route]
  unfold reward value
  rw [eq,vs]
  generalize I.vertices = us
  induction us with
  | nil => exact Rat.le_refl
  | cons v us ih =>
    rw [Orienteering.collect,Orienteering.collect]
    have := I.positive v
    by_cases h : 0 < J.w v
    · obtain ⟨same,val⟩ := paid v h
      have mem : v ∈ route x y xs → v ∈ (route x y xs).map p :=
        fun m => List.mem_map.mpr ⟨v,m,same⟩
      split <;> split <;> grind
    split <;> split <;> grind

theorem restore_any (I : Instance V) (n : Nat) (x y : V) (o : List (Node V n)) :
    length I x y (o.filterMap restore) ≤ length (subdivide I n) (.inl x) (.inl y) o ∧
    reward (subdivide I n) (.inl x) (.inl y) o ≤ reward I x y (o.filterMap restore) := by
  let st : DP.Labels V := ⟨fun _ => x,fun i => if i = 0 then [] else I.vertices⟩
  obtain ⟨le,re⟩ := restore_walk I n st (fun _ => true) (k:=0) (m:=1)
    (fun v _ => ⟨by simp [st],I.complete v⟩) x y o
  refine ⟨le,?_⟩
  rw [muted_reward _ _ _ _ (fun _ _ => rfl)] at re
  exact Rat.le_trans re (value_mono I (fun _ m => (List.mem_filter.mp m).1))

end Orienteering.Discount.Carve
