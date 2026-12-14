import Orienteering.Midpoints

/-! Two states for each ordered pair. They differ in their physical
locations and have identical sets of vertices eligible for past credit. -/
namespace Orienteering.Strip
open DP
variable {V : Type}

inductive State (V : Type) where
  | start
  | finish
  | before (x y : V)
  | after (x y : V)
  deriving DecidableEq

def loc (a b : V) : State V → V
  | .start => a
  | .finish => b
  | .before x _ => x
  | .after _ y => y

variable (I : Instance V)

def sides (a x y : V) :=
  I.vertices.filter (fun z => decide (2*I.d a z ≤ I.d a x + I.d a y))

def past (a : V) : State V → List V
  | .start => []
  | .finish => I.vertices
  | .before x y | .after x y => sides I a x y

theorem side_iff (a x y z : V) : z ∈ sides I a x y ↔ leftOf I a x y z := by
  simp [sides,leftOf,I.complete]

def orderedPairs := I.vertices.flatMap (fun x => I.vertices.map (fun y => (x,y)))
theorem pair_mem (x y : V) : (x,y) ∈ orderedPairs I := List.mem_flatMap.mpr
  ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩
theorem pair_size : (orderedPairs I).length ≤ I.vertices.length*I.vertices.length :=
  flat_bound (fun _ _ => by simp)

def interior := (orderedPairs I).flatMap fun z =>
  [State.before z.1 z.2, State.after z.1 z.2]

def states := State.start :: State.finish :: interior I
theorem all_states (i : State V) : i ∈ states I := by
  cases i with
  | start => exact .head _
  | finish => exact .tail _ (.head _)
  | before x y => exact .tail _ (.tail _ (List.mem_flatMap.mpr ⟨_,pair_mem I x y,.head _⟩))
  | after x y => exact .tail _ (.tail _ (List.mem_flatMap.mpr ⟨_,pair_mem I x y,.tail _ (.head _)⟩))

def space (m : Nat) := 2 + m*m*2

theorem states_le : (states I).length ≤ space I.vertices.length := by
  have aux : (interior I).length ≤ (orderedPairs I).length * 2 :=
    flat_bound (fun _ _ => Nat.le_refl _)
  have := Nat.mul_le_mul_right 2 (pair_size I)
  rw [states,List.length_cons,List.length_cons,space]; omega

def sink := (states I).length + 1

def decode : Nat → State V
  | 0 => .start
  | i+1 => (states I)[i]?.getD .finish

theorem decode_sink : decode I (sink I) = .finish := by simp [sink,decode]

def lab (a b : V) : Labels V :=
  ⟨fun k => loc a b (decode I k),fun k => past I a (decode I k)⟩

variable [DecidableEq V]

def encode : State V → Nat
  | .start => 0
  | .finish => sink I
  | .before x y => (states I).idxOf (.before x y) + 1
  | .after x y => (states I).idxOf (.after x y) + 1

theorem at_index {A : Type} [DecidableEq A] {x : A} {xs : List A} (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have m := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have ne : (y == x) = false := by simp [eq]
      simpa [List.idxOf_cons,ne] using ih m

theorem decode_encode (i : State V) : decode I (encode I i) = i := by
  cases i with
  | start => rfl
  | finish => exact decode_sink I
  | before x y =>
    rw [encode,decode,at_index (all_states I (.before x y))]; rfl
  | after x y =>
    rw [encode,decode,at_index (all_states I (.after x y))]; rfl

theorem node_bound (i : State V) : encode I i ≤ sink I := by
  have := List.idxOf_le_length (l := states I) (a := i)
  cases i <;> simp only [encode,sink] <;> omega

def region (a : V) (i j : State V) (z : V) : Bool :=
  decide (z ∉ past I a i ∧ z ∈ past I a j)

def Inside (a : V) (i j : State V) (vs : List V) :=
  ∀ z ∈ vs, z ∉ past I a i ∧ z ∈ past I a j

def windowOK (a : V) (i j : State V) (vs : List V) :=
  (past I a i).all (fun z => decide (z ∈ past I a j)) && vs.all (region I a i j)

theorem window_iff (a : V) (i j : State V) (vs : List V) :
    windowOK I a i j vs = true ↔ past I a i ⊆ past I a j ∧ Inside I a i j vs := by
  simp only [windowOK,Bool.and_eq_true,List.all_eq_true,region,decide_eq_true_eq,
    List.subset_def,Inside]

omit [DecidableEq V] in
theorem nested {a x y : V} {i : State V} (w : V)
    (h : w ∉ past I a i) (side : w ∈ sides I a x y) :
    past I a i ⊆ sides I a x y := by
  intro z hz
  rw [side_iff] at side ⊢
  cases i with
  | start => exact (List.not_mem_nil hz).elim
  | finish => exact (h (I.complete _)).elim
  | before u v | after u v =>
    simp only [past,side_iff,leftOf] at h hz
    unfold leftOf at side ⊢; grind

omit [DecidableEq V] in
theorem nested_right {a x y : V} {j : State V} (w : V)
    (h : w ∈ past I a j) (side : w ∉ sides I a x y) :
    sides I a x y ⊆ past I a j := by
  intro z hz
  simp only [side_iff,leftOf] at side hz
  cases j with
  | start => exact (List.not_mem_nil h).elim
  | finish => exact I.complete _
  | before u v | after u v =>
    simp only [past,side_iff,leftOf] at h ⊢
    grind

end Orienteering.Strip
