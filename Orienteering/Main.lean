import Orienteering.Witness
import Orienteering.Labels

/-!
A generic interface to the family of state graphs. ByRecords implements
the implication at the level of unrounded networks.
-/
namespace Orienteering

abbrev Family (V : Type) := V → V → List (DP.Graph V)

variable {V : Type} (I : Instance V) [DecidableEq V] (G : Family V)

/-- All guesses are fixed without the comparison path. -/
def walks : Lists V :=
  fun a b => (G a b).flatMap (DP.listed a b)

def algorithm (s t : V) (B : Rat) : List V := solve I (walks G) s t B

/-- Only the graph used to certify a path needs to be sound. Arbitrary
additional graphs cannot invalidate the returned answer: the reduction
recomputes both actual length and actual reward. -/
def Construction : Prop :=
  ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup →
    ∃ g ∈ G a b, (∃ l, DP.Labelled I a b g l) ∧ DP.Witness I a b o g

theorem quota_of_construction (build : Construction I G) : Covers I (walks G) := by
  intro a b hne o ho
  obtain ⟨g, hg, ⟨l, lab⟩, hw⟩ := build a b hne o ho
  obtain ⟨p, hp, hreward, hcost⟩ := DP.list_of_witness I (DP.Labelled.sound I lab) hw
  exact ⟨p, List.mem_flatMap.mpr ⟨g,hg,hp⟩, hreward, hcost⟩

/-- Performance implication for an arbitrary family of state graphs. -/
theorem main_of_construction (build : Construction I G)
    (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (algorithm I G s t B) ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t (algorithm I G s t B) :=
  main_of_covers I (walks G) (quota_of_construction I G build) s t B hB

/-- Number of guesses and largest column, uniformly over endpoint pairs. -/
def FamilySize (f d : Nat) : Prop :=
  ∀ a b, a ≠ b → (G a b).length ≤ f ∧ ∀ g ∈ G a b, g.cap ≤ d

theorem list_bound {f d : Nat} (h : FamilySize G f d) :
    SizeBound (walks G) (f * (d + 1)) I.vertices.length := by
  intro a b hab
  obtain ⟨hf, hd⟩ := h a b hab
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_right (d + 1) hf)
    apply flat_bound
    intro g hg
    rw [DP.listed, List.length_map]
    exact Nat.le_trans (DP.sink_size g) (Nat.add_le_add_right (hd g hg) 1)
  · intro p hp
    obtain ⟨g, _, hw⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact nodup_bound _ _ (tidy_proper a b v.path).1 (fun {x} _ => I.complete x)

/-- An explicit bound for the part of Algorithm 1 after graph construction
and table evaluation. The notation does not assert a time bound for
generating the graphs. -/
theorem outer_bounds {f d : Nat} (h : FamilySize G f d)
    (s t : V) (B : Rat) :
    let n := I.vertices.length
    let m := f * (d + 1)
    (queries I s t).length ≤ n * 2 ∧
    (candidates I (walks G) s t).length ≤ n * (m + m) ∧
    (algorithm I G s t B).length ≤ n + 1 ∧
    scanWork I s t B n (candidates I (walks G) s t) ≤
      n * (m + m) * scanCharge n (n + 1) :=
  reduction_work I (walks G) (list_bound I G h) s t B

end Orienteering
