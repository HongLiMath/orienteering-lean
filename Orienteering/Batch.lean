import Orienteering.InteriorBill

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


structure Group (V : Type) where
  zone : Zone V
  qs : List (V × V)

namespace Batch
variable {jobs : List (Group V)} {j k : Group V}

def acceptsPrice (I : Instance V) (j : Group V) (b : Block V) :=
  j.zone.acceptsBlock I b && free j.qs b

def table (I : Instance V) (fs : List (Frame V)) (j : Group V) :=
  Zone.pool I j.zone fs j.qs

def Apart (j k : Group V) := ∀ x, j.zone.allowed x → ¬ k.zone.allowed x
def Disjoint (jobs : List (Group V)) := jobs.Pairwise Apart

theorem table_eq (I : Instance V) (fs : List (Frame V)) (j : Group V) :
    table I fs j = (increments fs).filter (acceptsPrice I j) := by
  rw [table,Zone.pool,eligible,List.filter_filter]; rfl

omit [DecidableEq V] in
theorem sum_filter {U : Type} (xs : List U) (keep : U → Bool) (g : U → Rat) :
    total g (xs.filter keep) = total (fun x => if keep x then g x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,total]
    split
    · rw [total,ih]
    rw [Rat.zero_add,ih]

theorem batch_sum (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (g : Group V → Block V → Rat) :
    total (fun j => total (g j) (table I fs j)) jobs =
      total (fun b => total (fun j => if acceptsPrice I j b then g j b else 0) jobs)
        (increments fs) := by
  simp only [table_eq,sum_filter]
  exact swap jobs (increments fs) (fun j b => if acceptsPrice I j b then g j b else 0)

theorem inhabited (mb : b ∈ increments fs) : ∃ x, b.mask x := by
  obtain ⟨f,_,m⟩ := List.mem_flatMap.mp mb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact ⟨a,by simp [piece]⟩

omit [DecidableEq V] in
theorem exclusive (sep : Apart j k) (u : ∃ x, b.mask x)
    (m : acceptsPrice I j b) : ¬acceptsPrice I k b := by
  intro n
  obtain ⟨x,h⟩ := u
  exact sep x (Zone.accepts_iff.mp (Bool.and_eq_true _ _ |>.mp m).1 x h).1
    (Zone.accepts_iff.mp (Bool.and_eq_true _ _ |>.mp n).1 x h).1

omit [DecidableEq V] in
theorem unique_price (sep : Disjoint jobs) (u : ∃ x, b.mask x) (I : Instance V)
    (g : Group V → Rat) :
    total (fun j => if acceptsPrice I j b then g j else 0) jobs = 0 ∨
      ∃ j ∈ jobs, acceptsPrice I j b ∧
        total (fun k => if acceptsPrice I k b then g k else 0) jobs = g j := by
  induction jobs with
  | nil => exact .inl rfl
  | cons j jobs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rw [total]
    split
    · next m =>
      refine .inr ⟨j,List.mem_cons_self,m,?_⟩
      have z : total (fun k => if acceptsPrice I k b then g k else 0) jobs = 0 := by
        refine Eq.trans ?_ (Prune.sum_zero jobs)
        apply congr_total
        intro k n
        simp only [if_neg (exclusive (head _ n) u m)]
      rw [z,Rat.add_zero]
    rw [Rat.zero_add]
    rcases ih tail with z | ⟨k,n,m,eq⟩
    · exact .inl z
    exact .inr ⟨k,List.mem_cons_of_mem _ n,m,eq⟩

end Batch

end Orienteering.Discount
