import Orienteering.ParamVector
import Orienteering.GrowthChoiceProof

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

open Program
variable {js : List Job} {l r limit : Rat} {a y : V} {i j : Nat}

/-- The common list can be used to emit all ordinary arcs before any
quota is inspected. Endpoint indices come from the state graph. -/
def catalog (I : Instance V) (A : V → Bool) (a x y : V) (i j : Nat)
    (js : List Job) (limit η : Rat) (m : Nat) : List (Arc V) :=
  (grid js limit η m).map fun u => arc I A u a x y i j

theorem catalog_size (size : Size js m n) :
    (catalog I A a x y i j js limit η m).length ≤ gridCount n ∧
    ∀ e ∈ catalog I A a x y i j js limit η m, e.emit.length ≤ 2*I.vertices.length+1 := by
  constructor
  · rw [catalog,List.length_map]
    exact grid_count size _ _
  · intro e mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_le_succ (ordinary_size I A u x y)

theorem first_last (js : List Job) (limit η : Rat) (m : Nat) :
    ∃ us, grid js limit η m = 0 :: (us ++ [top limit js]) := ⟨_,rfl⟩

theorem last_credit (here : job I A ∈ js) (start : A x = true)
    (diam : ∀ z, I.d x z ≤ limit) (zs : List V) :
    value I zs ≤ (arc I A (top limit js) a x y i j).credit := by
  have included (v) (pos : 0 < I.w v) : v ∈ treeSet I A (top limit js) := by
    have h : upper I limit ≤ top limit js := top_bound limit here
    have up := Rat.mul_le_mul_of_nonneg_right h (I.positive v)
    have high := upper_high I limit v pos
    exact large_retained I (top_nonnegative ..) start diam (by grind)
  change value I zs ≤ value I (treeSet I A (top limit js))
  rw [Strip.same_value,Strip.same_value]
  apply Prune.Path.compare_sum
  intro z _
  have := I.positive z
  by_cases pos : 0 < I.w z
  · have mem := included z pos
    simp only [if_pos mem]
    split <;> grind
  split <;> split <;> grind

omit [DecidableEq V] in
theorem endpoints {xs : List Rat} (pair : Consecutive xs l r) : l ∈ xs ∧ r ∈ xs := by
  obtain ⟨a,b,eq⟩ := pair
  rw [eq]; simp

/-- Both ordinary records satisfy the existing interface at the *same*
multiplier. This is the empty-path case, with zero window saving. -/
theorem choices (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true)
    (diam : ∀ z, I.d x z ≤ limit) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (a : V) (i j : Nat) {line : Line V}
    (menu : catalog I A a x y i j js limit η m ⊆ line.slot.menu)
    (target : line.slot.target = reward I x y zs)
    (ref : line.reference = length I x y zs - (I.d a y - I.d a x))
    (saving : line.saving = 0) (err : 4*((I.vertices.length : Rat)*η) ≤ line.error) :
    OrdinaryChoice I l line (arc I A l a x y i j) ∧
    OrdinaryChoice I l line (arc I A r a x y i j) := by
  have gap := local_gap here pair
  have pos := gap.low
  have nonneg := Rat.mul_nonneg (Rat.natCast_nonneg (a := I.vertices.length)) mesh
  have inMenu (u) (mem : u ∈ grid js limit η m) : arc I A u a x y i j ∈ line.slot.menu :=
    menu (List.mem_map.mpr ⟨u,mem,rfl⟩)
  exact ⟨choice I pos start finish zs incl a i j (inMenu _ (endpoints pair).1)
      target ref saving (by grind),
    adjacent_choice I (Rat.le_trans pos gap.order) start (capped here pair mesh cover) diam
      finish zs incl a i j (inMenu _ (endpoints pair).2) target ref saving err⟩

/-- Every real edge of the second tree is nearly tight under the first
record, including an edge chosen only at a tie. -/
theorem exchange_cost (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    {u v : V} (edge : (graph (run I A r).periods).edge u v) :
    I.d u v ≤ prices (run I A l).periods (across u v) + 2 * error I.vertices.length η := by
  have weights : Weights (across u v) := by
    constructor
    · simp [across,Prune.Path.indicator,full]
    intro D
    simp only [across,Prune.Path.indicator]
    split <;> grind
  have gap := local_gap here pair
  have h := (record I A (Rat.le_trans gap.low gap.order)).1
  have bound := (endpoint_prices here pair fixed mesh cover weights).2
  rwa [h.tight edge] at bound

end Orienteering.Growth.Param
