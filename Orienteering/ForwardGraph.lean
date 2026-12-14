import Orienteering.ScaleGrid

/-! The graph for strictly increasing projection. We use a full pass
over the arc list for each possible step. This avoids needing a chosen
topological order. -/
namespace Orienteering.Grid
open DP
variable {V : Type} (I : Instance V)

def vertex (a b : V) : Nat → V
  | 0 => a
  | i+1 => I.vertices[i]?.getD b

theorem sink_vertex (a b : V) : vertex I a b (size I) = b := by
  simp [size,vertex]

theorem all_vertices (a b v : V) : ∃ j ≤ size I, vertex I a b j = v := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (I.complete v)
  exact ⟨i+1,by unfold size; omega, by rw [vertex,List.getElem?_eq_getElem hi]; exact eq⟩

def labels (a b : V) : Labels V :=
  ⟨vertex I a b, fun j =>
    I.vertices.filter fun v => decide (I.d a v ≤ I.d a (vertex I a b j))⟩

theorem remembered (a b v : V) (j : Nat) :
    v ∈ (labels I a b).past j ↔ I.d a v ≤ I.d a (vertex I a b j) := by
  simp [labels,I.complete]

def legal (a b : V) (h : Rat) (i j : Nat) : Bool :=
  let x := vertex I a b i
  let y := vertex I a b j
  decide (I.d a x < I.d a y ∧ step I a x y ≤ h)

def passes (es : List (Arc V)) : Nat → List (Arc V)
  | 0 => []
  | n+1 => passes es n ++ es

theorem mem_pass {es : List (Arc V)} {e : Arc V} {k : Nat} (he : e ∈ passes es k) : e ∈ es := by
  induction k with
  | zero => simp [passes] at he
  | succ k ih =>
    rw [passes,List.mem_append] at he
    exact he.elim ih id

theorem passes_size (es : List (Arc V)) (k : Nat) : (passes es k).length = k * es.length := by
  induction k with
  | zero => simp [passes]
  | succ k ih => rw [passes,List.length_append,ih,Nat.succ_mul]

variable [DecidableEq V]

def arc (a b : V) (h : Rat) (i j : Nat) : Arc V :=
  let y := vertex I a b j
  let c := step I a (vertex I a b i) y
  ⟨i,j,[vertex I a b i],value I [y],c,up (unit I h) c (cap I)⟩

def arcs (a b : V) (h : Rat) : List (Arc V) :=
  let nodes := List.range (size I + 1)
  nodes.flatMap fun i => (nodes.filter (legal I a b h i)).map (arc I a b h i)

theorem arc_mem {a b : V} {h : Rat} {e : Arc V} :
    e ∈ arcs I a b h ↔ ∃ i ≤ size I, ∃ j ≤ size I,
      I.d a (vertex I a b i) < I.d a (vertex I a b j) ∧
      step I a (vertex I a b i) (vertex I a b j) ≤ h ∧ arc I a b h i j = e := by
  simp only [arcs, List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,legal,
    decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,j,⟨hj,f,c⟩,rfl⟩
    exact ⟨i,hi,j,hj,f,c,rfl⟩
  · rintro ⟨i,hi,j,hj,f,c,rfl⟩
    exact ⟨i,hi,j,⟨hj,f,c⟩,rfl⟩

def build (a b : V) (h : Rat) : Graph V :=
  ⟨size I,if h = 0 then 0 else cap I,unit I h,value I [a],passes (arcs I a b h) (size I)⟩

theorem schedule_size (a b : V) (h : Rat) :
    (build I a b h).edges.length ≤ size I * ((size I + 1) * (size I + 1)) := by
  simp only [build,passes_size]
  apply Nat.mul_le_mul_left
  unfold arcs
  let nodes := List.range (size I+1)
  have row : ∀ i ∈ nodes,
      ((nodes.filter (legal I a b h i)).map (arc I a b h i)).length ≤ size I+1 := by
    intro i _
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [nodes])
  simpa only [nodes,List.length_range] using flat_bound
    (f := fun i => (nodes.filter (legal I a b h i)).map (arc I a b h i)) row

theorem data (a b : V) (h : Rat) (i j : Nat)
    (inc : I.d a (vertex I a b i) < I.d a (vertex I a b j)) :
    ArcData I (labels I a b) a (arc I a b h i j) [] [vertex I a b j] := by
  refine ⟨rfl,Rat.le_refl,?_,?_,?_,?_,Rat.le_refl⟩
  · intro v hv
    change v ∈ (labels I a b).past i at hv
    change v ∈ (labels I a b).past j
    rw [remembered] at hv ⊢
    grind
  · intro v hv
    rw [List.mem_singleton] at hv
    change v ∉ (labels I a b).past i
    rw [hv,remembered]
    exact Rat.not_le.mpr inc
  · intro v hv
    rw [List.mem_singleton] at hv
    change v ∈ (labels I a b).past j
    rw [hv, remembered]
    exact Rat.le_refl
  · intro v hv
    exact .tail _ hv

theorem labelled (a b : V) {h : Rat} (pos : 0 ≤ h) :
    Labelled I a b (build I a b h) (labels I a b) := by
  refine ⟨rfl,sink_vertex I a b,?_,?_,unit_pos I pos,?_,?_⟩
  · apply value_mono
    intro v hv
    change v ∈ [a] at hv
    rw [List.mem_singleton] at hv
    subst v
    rw [mem_eligible]
    exact ⟨.head _,(remembered I a b a 0).mpr Rat.le_refl⟩
  · intro e he
    obtain ⟨_,_,j,hj,_,_,rfl⟩ := (arc_mem I).mp (mem_pass he)
    exact hj
  · intro e he
    obtain ⟨i,_,j,_,_,c,rfl⟩ := (arc_mem I).mp (mem_pass he)
    obtain ⟨l,r,z,_⟩ := up_spec (unit_pos I pos) (step_nonneg I a _ _) (cap I)
      (Rat.le_trans c (fits I pos))
    exact ⟨l,r,z⟩
  · intro e he
    obtain ⟨i,_,j,_,f,_,rfl⟩ := (arc_mem I).mp (mem_pass he)
    exact ⟨_,_,data I a b h i j f⟩

end Orienteering.Grid
