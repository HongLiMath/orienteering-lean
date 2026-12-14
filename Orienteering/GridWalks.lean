import Orienteering.AdjacentTable

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}


def neighbors : List Rat → List (Rat × Rat)
  | [] => []
  | [_] => []
  | l :: r :: rs => (l,r) :: neighbors (r :: rs)

theorem neighbor_pair {xs : List Rat} : (l,r) ∈ neighbors xs ↔ Consecutive xs l r := by
  constructor
  · induction xs with
    | nil => simp [neighbors]
    | cons a xs ih =>
      cases xs with
      | nil => simp [neighbors]
      | cons b xs =>
        rw [neighbors,List.mem_cons]
        rintro (eq | m)
        · cases eq; exact ⟨[],xs,rfl⟩
        obtain ⟨c,d,e⟩ := ih m
        exact ⟨a::c,d,by rw [e]; rfl⟩
  rintro ⟨a,b,rfl⟩
  induction a with
  | nil => simp [neighbors]
  | cons u a ih =>
    rw [List.cons_append]
    generalize e : a ++ l :: r :: b = cs at *
    cases cs with
    | nil => contradiction
    | cons j js => rw [neighbors]; exact .tail _ ih

theorem neighbor_length (xs : List Rat) : (neighbors xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [neighbors]
  | cons v xs ih =>
    cases xs with
    | nil => simp [neighbors]
    | cons u xs =>
      rw [neighbors,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ ih

theorem first_rise (g : Rat → Rat) {k a b : Rat} (xs : List Rat)
    (low : g a < k) (high : k ≤ g b) :
    ∃ l r, Consecutive (a :: (xs ++ [b])) l r ∧ g l < k ∧ k ≤ g r := by
  induction xs generalizing a with
  | nil => exact ⟨a,b,⟨[],[],rfl⟩,low,high⟩
  | cons z zs ih =>
    by_cases reach : k ≤ g z
    · exact ⟨a,z,⟨[],zs ++ [b],rfl⟩,low,reach⟩
    obtain ⟨l,r,⟨p,q,e⟩,lo,hi⟩ := ih (a := z) (by grind)
    exact ⟨l,r,⟨a::p,q,by rw [List.cons_append,e]; rfl⟩,lo,hi⟩

def allWalks (I : Instance V) (A : V → Bool) (a x y : V) (i j : Nat)
    (js : List Job) (limit η : Rat) (m : Nat) :=
  catalog I A a x y i j js limit η m ++
    (neighbors (grid js limit η m)).flatMap fun p => extras I A p.1 p.2 a x y i j

theorem included_pair {a : V} {i j : Nat}
    (pair : Consecutive (grid js limit η m) l r) :
    extras I A l r a x y i j ⊆ allWalks I A a x y i j js limit η m :=
  fun _ e => List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨(l,r),neighbor_pair.mpr pair,e⟩))

theorem grid_nonneg (t : Rat) (mem : t ∈ grid js limit η m) : 0 ≤ t := by
  have ok := ordered_sorted (top_nonnegative limit js) (allPoints js limit η m)
  obtain ⟨head,_⟩ := List.pairwise_cons.mp ok
  rcases List.mem_cons.mp mem with rfl | mt
  · exact Rat.le_refl
  exact head _ mt

theorem all_size (here : job I A ∈ js) (start : A x = true) (finish : A y = true)
    (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit)
    (a : V) (i j : Nat) :
    let table := allWalks I A a x y i j js limit η m
    table.length ≤ (grid js limit η m).length * (1 + pairSize I.vertices.length) ∧
    ∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  have ok (p : Rat × Rat) (mp : p ∈ neighbors (grid js limit η m)) :=
    adjacent_table here (neighbor_pair.mp mp) start finish mesh cover diam a i j
  constructor
  · rw [allWalks,catalog,List.length_append,List.length_map,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (many_bound _ _
      (fun p m => (ok p m).1)) (Nat.mul_le_mul_right _ (neighbor_length _)))
  intro e mem
  rcases List.mem_append.mp mem with a' | b
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp a'
    exact ⟨arc_collects I (grid_nonneg t mt) start finish a i j,
      Nat.succ_le_succ (ordinary_size I A t x y)⟩
  obtain ⟨p,mp,e⟩ := List.mem_flatMap.mp b
  exact (ok p mp).2.1 _ e

end Orienteering.Growth.Param
