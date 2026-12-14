import Orienteering.ParamSearch
import Orienteering.GrowthMesh

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

def checks (I : Instance V) : List (Test V) :=
  I.vertices.map Test.active ++
    I.vertices.flatMap fun i => I.vertices.map (Test.linked i)

def moments (η : Rat) (m : Nat) := (List.range (m+1)).map fun i : Nat => (i : Rat) * η

def localPoints (I : Instance V) (A : V → Bool) (high limit η : Rat) (m : Nat) : List Rat :=
  breaks I η m ++ I.vertices.map (fun z => limit / I.w z) ++
    (moments η m).flatMap fun t => (checks I).map fun e => switch I A t e high

/-- The vertex type, distance function, and permanent set can all differ
from one interval to the next. -/
structure Job where
  U : Type
  eq : DecidableEq U
  data : Instance U
  keep : U → Bool

def job (I : Instance V) (A : V → Bool) : Job := ⟨V,inferInstance,I,A⟩

def Job.points (j : Job) (high limit η : Rat) (m : Nat) :=
  @localPoints j.U j.eq j.data j.keep high limit η m

def top (limit : Rat) : List Job → Rat
  | [] => 0
  | j :: js =>
    let up := upper j.data limit
    let rest := top limit js
    if up ≤ rest then rest else up

def allPoints (js : List Job) (limit η : Rat) (m : Nat) :=
  let high := top limit js
  js.flatMap fun j => j.points high limit η m

def core (high : Rat) (rs : List Rat) :=
  (rs.filter (fun x => decide (0 ≤ x ∧ x ≤ high))).mergeSort (fun a b => decide (a ≤ b))

def ordered (high : Rat) (rs : List Rat) := (0 : Rat) :: (core high rs ++ [high])

def grid (js : List Job) (limit η : Rat) (m : Nat) :=
  ordered (top limit js) (allPoints js limit η m)

variable {js : List Job} {limit η high l r : Rat} {m : Nat} {rs : List Rat}

theorem top_nonnegative (limit : Rat) (js : List Job) : 0 ≤ top limit js := by
  induction js with
  | nil => exact Rat.le_refl
  | cons j js ih =>
    simp only [top]
    split <;> grind

theorem top_bound (limit : Rat) {j : Job} (mem : j ∈ js) : upper j.data limit ≤ top limit js := by
  induction js with
  | nil => contradiction
  | cons j' js ih =>
    simp only [top]
    rcases List.mem_cons.mp mem with rfl | old
    · split <;> grind
    specialize ih old
    split <;> grind

theorem in_core : z ∈ core high rs ↔ z ∈ rs ∧ 0 ≤ z ∧ z ≤ high := by simp [core]

theorem ordered_sorted (pos : 0 ≤ high) (rs : List Rat) :
    (ordered high rs).Pairwise (· ≤ ·) := by
  have order : (core high rs).Pairwise (· ≤ ·) := by
    have h := List.sorted_mergeSort (le := fun a b : Rat => decide (a ≤ b))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Rat.le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Rat.le_total)
      (rs.filter (fun x => decide (0 ≤ x ∧ x ≤ high)))
    simpa only [decide_eq_true_eq,core] using h
  rw [ordered,List.pairwise_cons,List.pairwise_append]
  exact ⟨fun x m => by simp only [List.mem_append,List.mem_singleton,in_core] at m; grind,
    order,by simp,fun x m y e => by
      obtain rfl := List.eq_of_mem_singleton e
      exact (in_core.mp m).2.2⟩

def Consecutive (xs : List Rat) (l r : Rat) :=
  ∃ a b, xs = a ++ l :: r :: b

structure Gap (rs : List Rat) (high l r : Rat) : Prop where
  low : 0 ≤ l
  order : l ≤ r
  highBound : r ≤ high
  none : ∀ x ∈ rs, l < x → x < r → False

theorem ordered_gap (pos : 0 ≤ high) (pair : Consecutive (ordered high rs) l r) :
    Gap rs high l r := by
  obtain ⟨a,b,eq⟩ := pair
  have bounds (x) (m : x ∈ ordered high rs) : 0 ≤ x ∧ x ≤ high := by
    simp only [ordered,List.mem_cons,List.mem_append,in_core] at m
    grind
  have low := (bounds l (by rw [eq]; simp)).1
  have hi := (bounds r (by rw [eq]; simp)).2
  have h := ordered_sorted pos rs
  rw [eq,List.pairwise_append] at h
  have tail := List.pairwise_cons.mp h.2.1
  refine ⟨low,tail.1 _ (.head _),hi,?_⟩
  intro z mem lt gt
  have mz : z ∈ ordered high rs :=
    .tail _ (List.mem_append.mpr (.inl (in_core.mpr ⟨mem,by grind,by grind⟩)))
  rw [eq] at mz
  rcases List.mem_append.mp mz with first | last
  · exact Rat.not_le.mpr lt (h.2.2 _ first _ (.head _))
  rcases List.mem_cons.mp last with e | last
  · grind
  rcases List.mem_cons.mp last with e | last
  · grind
  exact Rat.not_le.mpr gt ((List.pairwise_cons.mp tail.2).1 _ last)

theorem local_gap (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r) :
    Gap (localPoints I A (top limit js) limit η m) (top limit js) l r := by
  have g := ordered_gap (rs := allPoints js limit η m) (top_nonnegative limit js) pair
  exact ⟨g.low,g.order,g.highBound,fun x mem => g.none x (List.mem_flatMap.mpr ⟨_,here,mem⟩)⟩

theorem capped (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (step : 0 ≤ η) (cover : limit ≤ (m : Rat) * η) : Adjacent I l r limit η := by
  have g := local_gap here pair
  refine ⟨g.order,step,?_⟩
  intro z
  apply Rat.not_lt.mp
  intro bad
  obtain ⟨pos,k,mk,a,b⟩ := penalty_tick g.low (I.positive z) step cover bad
  have mem : (k : Rat)*η/I.w z ∈ breaks I η m := by
    refine List.mem_flatMap.mpr ⟨_,I.complete z,?_⟩
    rw [if_pos pos]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le mk),rfl⟩
  exact g.none _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem)))) a b

omit [DecidableEq V] in
theorem check_mem (I : Instance V) (e : Test V) : e ∈ checks I := by
  cases e <;> simp [checks,I.complete]

theorem invariant_test (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (sampled : t ∈ moments η m) (pos : 0 ≤ t) (e : Test V)
    (a : l < u) (b : u ≤ z) (c : z < r) :
    ask I A t e u = ask I A t e z := by
  have h := local_gap here pair
  have low := h.low
  have high := h.highBound
  have pu : 0 ≤ u := by grind
  cases left : ask I A t e u with
  | true => exact (ask_mono I fixed pos e u z pu b left).symm
  | false =>
    cases right : ask I A t e z with
    | false => rfl
    | true =>
      have cuts := switch_exact I fixed pos e (high := top limit js)
        pu b (by grind) left right
      have mem : switch I A t e (top limit js) ∈ localPoints I A (top limit js) limit η m :=
        List.mem_append.mpr (.inr (List.mem_flatMap.mpr
          ⟨t,sampled,List.mem_map.mpr ⟨e,check_mem _ _,rfl⟩⟩))
      exact (h.none _ mem (by grind) (by grind)).elim

/-- All intervals see the same partition and activity answers at every
sampled time throughout each open multiplier range. -/
theorem partition_agreement (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (step : 0 ≤ η) {k : Nat} (mk : k ≤ m)
    (a : l < u) (b : u ≤ z) (c : z < r) :
    let p := sample I A u ((k : Rat)*η)
    let q := sample I A z ((k : Rat)*η)
    (∀ i j, p.rep i = p.rep j ↔ q.rep i = q.rep j) ∧
    (∀ i, p.active i ↔ q.active i) := by
  have mem : (k : Rat)*η ∈ moments η m :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le mk),rfl⟩
  have h (e) := invariant_test here pair fixed mem (Rat.mul_nonneg Rat.natCast_nonneg step) e a b c
  constructor
  · intro i j
    simpa [ask,read] using h (.linked i j)
  · intro i
    simpa [ask,read] using h (.active i)

end Orienteering.Growth.Param
