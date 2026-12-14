import Orienteering.Resources
import Orienteering.BoundaryStates

/-! A single unrounded network for every radius. All boundaries are
generated from pairs of input vertices. An interval arc pays for both
its endpoints. A connector arc never credits either endpoint. -/
namespace Orienteering.Strip
open DP Program
variable {V : Type}

abbrev Pool (V : Type) := V → V → Rat → State V → State V → List (List V)

variable (I : Instance V) [DecidableEq V] (P : Pool V) (a b : V) (R : Rat)

def link (a x y : V) : Arc V :=
  ⟨encode I (.before x y),encode I (.after x y),[x],0,Grid.step I a x y,0⟩

def segment (i j : State V) (o : List V) : Arc V :=
  let x := loc a b i
  let y := loc a b j
  ⟨encode I i,encode I j,x::o,reward I x y o,length I x y o + I.d a x - I.d a y,0⟩

def block (i j : State V) : List (Arc V) :=
  let between := fun o => windowOK I a i j (route (loc a b i) (loc a b j) o)
  ((P a b R i j).filter between).map (segment I a b i j)

def network : Builder V := fun a b R =>
  ⟨sink I,((orderedPairs I).map fun z => link I a z.1 z.2) ++
    (states I).flatMap fun i => (states I).flatMap (block I P a b R i)⟩

theorem link_mem (x y : V) : link I a x y ∈ (network I P a b R).arcs :=
  List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,pair_mem I x y,rfl⟩))

theorem segment_mem {i j : State V} {o : List V} (m : o ∈ P a b R i j)
    (nested : past I a i ⊆ past I a j)
    (inside : Inside I a i j (route (loc a b i) (loc a b j) o)) :
    segment I a b i j o ∈ (network I P a b R).arcs :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,all_states I i,
    List.mem_flatMap.mpr ⟨j,all_states I j,List.mem_map.mpr
      ⟨o,List.mem_filter.mpr ⟨m,(window_iff I _ _ _ _).mpr ⟨nested,inside⟩⟩,rfl⟩⟩⟩))

theorem value_empty : value I [] = 0 := by
  unfold value
  generalize I.vertices = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [collect,ih,Rat.zero_add]

theorem link_spec (x y : V) :
    ArcData I (lab I a b) a (link I a x y) [] [] := by
  constructor
  · simp [lab,link,decode_encode,loc]
  · simp only [lab,link,decode_encode,loc,length,Grid.step]; exact Rat.le_refl
  · simp [lab,link,decode_encode,past]
  · simp
  · simp
  · simp
  · rw [value_empty]; exact Rat.le_refl

theorem segment_spec {i j : State V} {o : List V} (nested : past I a i ⊆ past I a j)
    (inside : Inside I a i j (route (loc a b i) (loc a b j) o)) :
    ArcData I (lab I a b) a (segment I a b i j o) o (route (loc a b i) (loc a b j) o) := by
  constructor
  · simp only [lab,segment,decode_encode]
  · simp only [lab,segment,decode_encode]; exact Rat.le_refl
  · simp only [lab,segment,decode_encode]; exact nested
  · simp only [lab,segment,decode_encode]
    exact fun v m => (inside v m).1
  · simp only [lab,segment,decode_encode]
    exact fun _ m => (inside _ m).2
  · simp [lab,segment,decode_encode]
  · exact Rat.le_refl

theorem arc_cases {e : Arc V} (m : e ∈ (network I P a b R).arcs) :
    (∃ x y, e = link I a x y) ∨
    ∃ i j o, o ∈ P a b R i j ∧ past I a i ⊆ past I a j ∧
      Inside I a i j (route (loc a b i) (loc a b j) o) ∧ e = segment I a b i j o := by
  rcases List.mem_append.mp m with linkM | segmentM
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp linkM
    exact .inl ⟨z.1,z.2,rfl⟩
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp segmentM
    obtain ⟨j,_,col⟩ := List.mem_flatMap.mp row
    obtain ⟨o,entry,rfl⟩ := List.mem_map.mp col
    obtain ⟨mem,test⟩ := List.mem_filter.mp entry
    obtain ⟨sub,ok⟩ := (window_iff I _ _ _ _).mp test
    exact .inr ⟨i,j,o,mem,sub,ok,rfl⟩

theorem valid : Valid I a b (network I P a b R) (lab I a b) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change loc a b (decode I (sink I)) = b
    rw [decode_sink]; rfl
  · intro e m
    rcases arc_cases I P a b R m with ⟨x,y,rfl⟩ | ⟨i,j,o,_,_,_,rfl⟩
    · exact node_bound I (.after x y)
    · exact node_bound I j
  · intro e m
    rcases arc_cases I P a b R m with ⟨x,y,rfl⟩ | ⟨i,j,o,_,sub,inside,rfl⟩
    · exact ⟨_,_,link_spec I a b x y⟩
    · exact ⟨_,_,segment_spec I a b sub inside⟩

def PoolSize (P : Pool V) (k width : Nat) :=
  ∀ a b R i j, (P a b R i j).length ≤ k ∧ ∀ p ∈ P a b R i j, p.length ≤ width

def networkBound (m k width : Nat) :=
  (space m + 1) + (m*m + space m * (space m * k)) + (width+1)

theorem network_size {k width : Nat} (bound : PoolSize P k width) :
    NetworkSize I (network I P) (networkBound I.vertices.length k width) := by
  intro s t _ r _
  have rows (i : State V) :
      ((states I).flatMap (block I P s t r i)).length ≤ space I.vertices.length * k := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right k (states_le I))
    apply flat_bound
    intro j _
    simp only [block,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (bound s t r i j).1
  have arcs := Nat.le_trans (flat_bound (xs := states I)
    (f := fun i => (states I).flatMap (block I P s t r i)) (fun i _ => rows i))
    (Nat.mul_le_mul_right _ (states_le I))
  unfold networkBound
  refine ⟨?_,?_,?_⟩
  · change sink I ≤ _
    unfold sink
    have := states_le I
    omega
  · simp only [network,List.length_append,List.length_map]
    have := pair_size I
    omega
  · intro e m
    rcases arc_cases I P s t r m with ⟨x,y,rfl⟩ | ⟨i,j,o,h,_,_,rfl⟩
    · simp only [link,List.length_cons,List.length_nil]; omega
    · simp only [segment,List.length_cons]
      have := (bound s t r i j).2 _ h
      omega

end Orienteering.Strip
