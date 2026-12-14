import Orienteering.PrefixBound

/-! A lower bound that is additive over vertices. An internal vertex
must use two distinct neighbours, and a distinct endpoint must use one.
Quantize these prices once before the knapsack computation. -/
namespace Orienteering.Incident
open Grid Strip
variable {V : Type} (I : Instance V) [DecidableEq V]

def cheaper (r s : Rat) := if r ≤ s then r else s

def cheapest (f : V → Rat) (base : Rat) : List V → Rat
  | [] => base
  | z::zs => cheaper (f z) (cheapest f base zs)

omit [DecidableEq V] in
theorem cheapest_le (f : V → Rat) (base : Rat) {v : V} {vs : List V} (mem : v ∈ vs) :
    cheapest f base vs ≤ f v := by
  induction vs with
  | nil => contradiction
  | cons z zs ih =>
    rw [cheapest]
    rcases List.mem_cons.mp mem with rfl | h
    · exact by unfold cheaper; split <;> grind
    exact Rat.le_trans (by unfold cheaper; split <;> grind) (ih h)

def one (R : Rat) (v : V) :=
  cheapest (I.d v) (12*R) (I.vertices.erase v)

def two (R : Rat) (v : V) :=
  let A := I.vertices.erase v
  cheapest (fun u => I.d v u + cheapest (I.d v) (12*R) (A.erase u)) (24*R) A

def price (x y : V) (R : Rat) (v : V) : Rat :=
  if v = x ∨ v = y then (if x = y then 0 else one I R v) else two I R v

theorem one_le (R : Rat) {v z : V} (ne : z ≠ v) : one I R v ≤ I.d v z :=
  cheapest_le _ _ ((List.mem_erase_of_ne ne).mpr (I.complete z))

theorem two_le (R : Rat) {u v z : V} (l : u ≠ v) (r : z ≠ v) (d : z ≠ u) :
    two I R v ≤ I.d u v + I.d v z := by
  have m := (List.mem_erase_of_ne l).mpr (I.complete u)
  have n := (List.mem_erase_of_ne d).mpr ((List.mem_erase_of_ne r).mpr (I.complete z))
  apply Rat.le_trans (cheapest_le _ _ m)
  have aux := cheapest_le (I.d v) (12*R) n
  rw [I.symm u v]
  grind

/-- An entering edge has already been paid for once at its first end. -/
theorem rest (R : Rat) (x y u v : V) (vs : List V)
    (nd : (u::v::vs).Nodup) (last : ends y (v::vs)) (fresh : x ∉ v::vs) :
    DP.total (price I x y R) (v::vs) ≤ I.d u v + 2*along I.d (v::vs) := by
  induction vs generalizing u v with
  | nil =>
    have same := end_single last
    subst y
    have ne := (List.nodup_cons.mp nd).1
    have n : u ≠ v := fun e => ne (by rw [e]; exact .head _)
    have diff : x ≠ v := fun e => fresh (by rw [e]; exact .head _)
    have b := one_le I R n
    rw [I.symm v u] at b
    simp only [DP.total,price,
      if_neg diff,along]
    grind
  | cons z zs ih =>
    obtain ⟨nu,tail⟩ := List.nodup_cons.mp nd
    have u' : u ≠ v := fun h => nu (by rw [h]; exact .head _)
    have z' : z ≠ v := fun h => (List.nodup_cons.mp tail).1 (by rw [← h]; exact .head _)
    have diff : z ≠ u := fun h => nu (by rw [← h]; exact .tail _ (.head _))
    have no : ¬ (v = x ∨ v = y) := by
      rintro (h|h)
      · exact fresh (by rw [← h]; exact .head _)
      · have m := (endpoints (x := z) ⟨⟨_,rfl⟩,end_cons last⟩).2
        exact (List.nodup_cons.mp tail).1 (h.symm ▸ m)
    have b := two_le I R u' z' diff
    have suffix := ih v z tail (end_cons last) (fun m => fresh (.tail _ m))
    rw [DP.total,show price I x y R v = two I R v by rw [price,if_neg no],along]
    grind

theorem lower (R : Rat) {x y : V} {vs : List V} (e : Ends x y vs) (nd : vs.Nodup) :
    DP.total (price I x y R) vs ≤ 2*along I.d vs := by
  obtain ⟨⟨xs,rfl⟩,last⟩ := e
  cases xs with
  | nil =>
    have same := end_single last
    subst y
    simp [DP.total,price,along]
    grind
  | cons z zs =>
    have away := (List.nodup_cons.mp nd).1
    have tail := end_cons last
    have ne : x ≠ y := by
      intro eq
      exact away (eq.symm ▸ (endpoints (x := z) ⟨⟨zs,rfl⟩,tail⟩).2)
    have b := one_le I R (v := x) (z := z) (fun h => away (by rw [← h]; exact .head _))
    have rest := rest I R x y x z zs nd tail away
    rw [DP.total,show price I x y R x = one I R x by simp [price,ne],along]
    grind

end Orienteering.Incident
