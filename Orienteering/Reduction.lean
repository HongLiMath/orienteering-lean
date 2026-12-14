import Orienteering.Optimum

/-! Theorem 1 from Theorem 2, following Section 1.1 and Algorithm 1.
An oracle here is simply a finite list-producing function. All quantifiers in
Covers are outside the algorithm. In particular it never receives the comparison
path, its reward, or OPT as input. -/
namespace Orienteering

abbrev Lists (V : Type) := V → V → List (List V)

variable {V : Type} (I : Instance V) [DecidableEq V] (L : Lists V)

/-- The combinatorial assertion in Theorem 2. The same list must serve
every simple comparison path for the given pair of endpoints. -/
def Covers : Prop :=
  ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup →
    ∃ p ∈ L a b, reward I a b o ≤ reward I a b p ∧
      excess I a b p ≤ 2 * excess I a b o

def pivots (s t : V) := I.vertices.filter (fun v => decide (v ≠ s ∧ v ≠ t))

def arms (s t u : V) : List (List V) :=
  (L s u).map (fun p => p ++ [u]) ++ (L u t).map (fun p => u :: p)

def candidates (s t : V) := (pivots I s t).flatMap (arms L s t)

def solve (s t : V) (B : Rat) : List V :=
  best I s t B (candidates I L s t)

/-- Feasibility is unconditional, even for an arbitrary list-producing
procedure. The incumbent is initialized to the direct walk. -/
theorem budget (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (solve I L s t B) ≤ B :=
  (best_spec I s t B hB _).1

private theorem competes {s t : V} {B : Rat} (hB : I.d s t ≤ B)
    {p : List V} (hm : p ∈ candidates I L s t) (hp : length I s t p ≤ B) :
    reward I s t p ≤ reward I s t (solve I L s t B) :=
  (best_spec I s t B hB _).2 p (.tail _ hm) hp

/-- A single computed walk competes simultaneously against all feasible
walks. The pivot, arm and comparison walk occur only in this proof. -/
theorem against_walk (hL : Covers I L) (s t : V) (B : Rat)
    (hB : I.d s t ≤ B) (o : List V) (ho : length I s t o ≤ B) :
    reward I s t o ≤ 2 * reward I s t (solve I L s t B) := by
  let xs := tidy s t o
  have hxs : length I s t xs ≤ B :=
    Rat.le_trans (shortcut_length I s t (tidy_sublist s t o)) ho
  apply Rat.le_trans (tidy_reward I s t o)
  change reward I s t xs ≤ _
  by_cases hd : reward I s t xs ≤ 2 * reward I s t []
  · have h : reward I s t [] ≤ reward I s t (solve I L s t B) :=
      (best_spec I s t B hB _).2 [] (.head _) hB
    grind
  obtain ⟨l, u, r, heq, hus, hut, hl, hr, hwl, hwr⟩ :=
    split_half I s t xs (tidy_proper s t o) (Rat.not_le.mp hd)
  have hu : u ∈ pivots I s t :=
    List.mem_filter.mpr ⟨I.complete u, decide_eq_true ⟨hus, hut⟩⟩
  rw [heq, join_length] at hxs
  rcases Rat.le_total (a := excess I s u l) (b := excess I u t r) with h | h
  · obtain ⟨p, hmem, hw, he⟩ := hL s u hus.symm l hl
    have feasible : length I s t (p ++ [u]) ≤ B := by
      rw [join_length I s u t p [], length]
      unfold excess at he h
      grind
    have member : p ++ [u] ∈ candidates I L s t :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_append.mpr
        (.inl (List.mem_map.mpr ⟨p, hmem, rfl⟩))⟩
    have better := Rat.le_trans hw (Rat.le_trans (append_reward I s u t p)
      (competes I L hB member feasible))
    grind
  · obtain ⟨p, hmem, hw, he⟩ := hL u t hut r hr
    have feasible : length I s t (u :: p) ≤ B := by
      rw [length]
      unfold excess at he h
      grind
    have member : u :: p ∈ candidates I L s t :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_append.mpr
        (.inr (List.mem_map.mpr ⟨p, hmem, rfl⟩))⟩
    have better := Rat.le_trans hw (Rat.le_trans (prepend_reward I s u t p)
      (competes I L hB member feasible))
    grind

/-- The performance guarantee of Theorem 1, conditional on list coverage.
Multiplication by two keeps the statement exact for rational rewards. -/
theorem main_of_covers (hL : Covers I L) (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (solve I L s t B) ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t (solve I L s t B) := by
  obtain ⟨o, ho, hopt⟩ := (optimum_spec I s t B hB).1
  exact ⟨budget I L s t B hB, hopt ▸ against_walk I L hL s t B hB o ho⟩

end Orienteering
