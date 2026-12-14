import Orienteering.PrefixCorrect
import Orienteering.StripCatalog

/-! The active prefix computation no longer needs its vertex memory at
the last vertex. Merge once more by charge, then remove repeated visits. -/
namespace Orienteering.Prefix
open Grid Strip
variable {V : Type} (I : Instance V) [DecidableEq V]

def index (R : Rat) (q : Row V) :=
  up (quantum I R) (along I.d q.visits) (width (size I))

def eligible (a : V) (R : Rat) (A : List V) (x y : V) :=
  (table I a R A x I.vertices.length).filter fun q =>
    decide (q.last = y ∧ along I.d q.visits ≤ ceiling I R)

def finalRows (a : V) (R : Rat) (A : List V) (x y : V) :=
  Frontier.trim (index I R) (score I) (eligible I a R A x y)

def pool : Pool V := fun a b R i j =>
  let x := loc a b i
  let y := loc a b j
  (finalRows I a R (available I a i j) x y).map (fun q => tidy x y q.visits)

omit [DecidableEq V] in
theorem index_bound (R : Rat) (q : Row V) :
    index I R q ≤ width (size I) := by
  have aux (k : Nat) : up (quantum I R) (along I.d q.visits) k ≤ k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [up]; split <;> omega
  exact aux _

theorem pool_size : PoolSize (pool I) (width (size I)+1) I.vertices.length := by
  intro a b R i j
  constructor
  · rw [pool,List.length_map]
    let xs := eligible I a R (available I a i j) (loc a b i) (loc a b j)
    have le := Frontier.width (index I R) (score I) xs (List.range (width (size I)+1))
      (fun q _ => List.mem_range.mpr (Nat.lt_succ_of_le (index_bound I R q)))
    rw [List.length_range] at le
    exact le
  · intro p m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    exact nodup_bound _ _ (tidy_proper _ _ _).1 (fun _ _ => I.complete _)

omit [DecidableEq V] in
theorem cost_eq {x y : V} {vs : List V} (e : Ends x y vs) :
    length I x y vs = along I.d vs := by
  obtain ⟨⟨xs,hx⟩,⟨ys,hy⟩⟩ := e
  have close : along I.d (vs++[y]) = along I.d vs := by
    rw [hy,along_join,I.diag]
    simp only [along,Rat.add_zero]
  rw [← route_length,route,hx,List.cons_append,along,I.diag,Rat.zero_add]
  rw [hx,List.cons_append] at close
  exact close

theorem endpoint_gain (x y : V) (vs : List V) :
    value I vs ≤ reward I x y (tidy x y vs) :=
  Rat.le_trans (value_mono I (xs := vs) (ys := route x y vs)
    (fun _ m => .tail _ (List.mem_append.mpr (.inl m)))) (tidy_reward I x y vs)

theorem finish {x y a : V} {R : Rat} {vs A : List V} (pos : 0 ≤ R)
    (e : Ends x y vs) (nd : vs.Nodup) (avail : vs ⊆ A)
    (lim : Limited I a R vs) (sm : Small I a R vs) :
    ∃ q ∈ finalRows I a R A x y, q.visits ⊆ A ∧
      value I vs ≤ reward I x y (tidy x y q.visits) ∧
      length I x y (tidy x y q.visits) ≤ along I.d vs + unit I R := by
  have len := nodup_bound _ _ nd (fun _ _ => I.complete _)
  have room : I.vertices.length ≤ size I := Nat.le_succ _
  obtain ⟨q,m,h⟩ := represents pos _ room (Nat.le_succ_of_le len) e nd avail lim sm
  have bound := Rat.le_trans h.price (enough I pos lim sm nd room)
  have qual : q ∈ eligible I a R A x y :=
    List.mem_filter.mpr ⟨m,decide_eq_true ⟨h.last,bound⟩⟩
  obtain ⟨r,rm,keyEq,val⟩ := Frontier.best (index I R) (score I) qual
  obtain ⟨member,ok⟩ := List.mem_filter.mp (Frontier.trim_mem _ _ rm)
  obtain ⟨last,cap⟩ := of_decide_eq_true ok
  have good := valid (avail (endpoints e).1) member
  have endR := good.endpoints
  rw [last] at endR
  refine ⟨r,rm,good.eligible,Rat.le_trans (Rat.le_trans h.reward val) (endpoint_gain I x y _),?_⟩
  apply Rat.le_trans (shortcut_length I x y (tidy_sublist x y r.visits))
  rw [cost_eq I endR]
  have nn := quantum_nonneg I pos
  have low := (up_spec nn (along_nonneg I r.visits) (width (size I)) cap).1
  have high := (up_spec nn (along_nonneg I q.visits) (width (size I)) bound).2.1
  unfold index at keyEq
  rw [keyEq] at low
  have budget := quantum_eq I R
  change (((I.vertices.length + 1 : Nat) : Rat) * quantum I R) = unit I R at budget
  rw [Rat.natCast_add,Rat.add_mul] at budget
  have := h.price
  grind

theorem serves : Serves I (pool I) := by
  intro a b R pos i j vs e nd lim sm _ inside
  have nonneg : 0 ≤ R := by grind
  have avail : vs ⊆ available I a i j :=
    fun v m => (mem_available I a i j v).mpr (inside v m)
  obtain ⟨q,m,sub,gain,cost⟩ := finish I nonneg e nd avail lim sm
  obtain ⟨w,save,plan,flow⟩ := comparison_flow I a R nonneg e
  refine ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,?_,gain,w,save,plan,by grind⟩
  intro z hz
  rw [route,List.mem_cons,List.mem_append,List.mem_singleton] at hz
  rcases hz with rfl | h | rfl
  · exact inside _ (endpoints e).1
  · exact (mem_available I a i j _).mp (sub ((tidy_sublist _ _ _).subset h))
  · exact inside _ (endpoints e).2

end Orienteering.Prefix
