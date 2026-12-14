import Orienteering.PrefixWork

/-! A zero-one knapsack with mandatory items. Each input vertex is
processed once. Rows are actual sublists, and only the integer price
is used as a key. The score is the true reward of the sublist. -/
namespace Orienteering.Knapsack
open Strip
variable {V : Type} (I : Instance V) [DecidableEq V]
variable (c : V → Nat) (forced : V → Bool)

def cost (xs : List V) := (xs.map c).sum

def choices (v : V) (ps : List (List V)) :=
  (ps.map (v::·)) ++ (if forced v then [] else ps)

def table : List V → List (List V)
  | [] => [[]]
  | v::vs => Frontier.trim (cost c) (value I) (choices forced v (table vs))

theorem sub {A q : List V} (m : q ∈ table I c forced A) : q.Sublist A := by
  induction A generalizing q with
  | nil => obtain rfl := List.mem_singleton.mp m; exact .slnil
  | cons v vs ih =>
    rcases List.mem_append.mp (Frontier.trim_mem _ _ m) with t | s
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp t
      exact .cons₂ v (ih h)
    split at s
    · contradiction
    exact .cons v (ih s)

theorem better {A xs : List V} (nd : A.Nodup) (take : xs.Sublist A)
    (must : ∀ z ∈ A, forced z = true → z ∈ xs) :
    ∃ q ∈ table I c forced A, cost c q = cost c xs ∧ value I xs ≤ value I q := by
  induction A generalizing xs with
  | nil =>
    have e : xs = [] := by simpa using take
    subst xs
    exact ⟨[],.head _,rfl,Rat.le_refl⟩
  | cons v vs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp take with skip | ⟨ys,rfl,t⟩
    · have free : forced v ≠ true :=
        fun h => fresh (skip.subset (must v (.head _) h))
      obtain ⟨p,m,eq,le⟩ := ih nd' skip (fun z zm => must z (.tail _ zm))
      have pm : p ∈ choices forced v (table I c forced vs) :=
        List.mem_append.mpr (.inr (by rw [if_neg free]; exact m))
      obtain ⟨q,qm,k,b⟩ := Frontier.best (cost c) (value I) pm
      exact ⟨q,qm,k.trans eq,Rat.le_trans le b⟩
    · have rest : ∀ z ∈ vs, forced z = true → z ∈ ys := by
        intro z zm h
        rcases List.mem_cons.mp (must z (.tail _ zm) h) with rfl | m
        · contradiction
        exact m
      obtain ⟨p,m,eq,le⟩ := ih nd' t rest
      have pm : v::p ∈ choices forced v (table I c forced vs) :=
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,m,rfl⟩))
      obtain ⟨q,qm,k,b⟩ := Frontier.best (cost c) (value I) pm
      refine ⟨q,qm,?_,Rat.le_trans ?_ b⟩
      · rw [k]
        exact congrArg (c v + ·) eq
      · have a := value_append I (xs := [v]) (ys := ys) (take.nodup nd)
        have d := value_append I (xs := [v]) (ys := p) (((sub I c forced m).cons₂ v).nodup nd)
        simp only [List.cons_append,List.nil_append] at a d
        grind

omit [DecidableEq V] in
theorem cost_le {K : Nat} (cap : ∀ z, c z ≤ K) (vs : List V) : cost c vs ≤ vs.length*K := by
  induction vs with
  | nil => simp [cost]
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (cap v) ih

theorem table_count {K : Nat} (cap : ∀ z, c z ≤ K) (A : List V) :
    (table I c forced A).length ≤ A.length*K+1 := by
  cases A with
  | nil => simp [table]
  | cons v vs =>
    let ps := table I c forced vs
    let qs := choices forced v ps
    let bound := (v::vs).length*K+1
    have b : (Frontier.trim (cost c) (value I) qs).length ≤ (List.range bound).length := by
      apply Frontier.width
      intro q m
      have len : q.length ≤ (v::vs).length := by
        rcases List.mem_append.mp m with take | skip
        · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp take
          exact Nat.succ_le_succ (sub I c forced pm).length_le
        split at skip
        · contradiction
        exact Nat.le_succ_of_le (sub I c forced skip).length_le
      exact List.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_trans (cost_le c cap q) (Nat.mul_le_mul_right K len)))
    rw [List.length_range] at b
    exact b

theorem permutation {xs ys : List V} (a : xs.Nodup) (b : ys.Nodup)
    (same : ∀ z, z ∈ xs ↔ z ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => exact (List.not_mem_nil ((same y).mpr (.head _))).elim
  | cons x xs ih =>
    have m := (same x).mp (.head _)
    apply List.Perm.trans _ (List.perm_cons_erase m).symm
    apply List.Perm.cons
    apply ih (List.nodup_cons.mp a).2 (b.erase x)
    intro z
    by_cases eq : z = x
    · subst z
      exact iff_of_false (List.nodup_cons.mp a).1 b.not_mem_erase
    rw [List.mem_erase_of_ne eq,← same z,List.mem_cons,or_iff_right eq]

theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem cover {A xs : List V} (nd : A.Nodup) (simple : xs.Nodup) (avail : xs ⊆ A)
    (must : ∀ z ∈ A, forced z = true → z ∈ xs) :
    ∃ q ∈ table I c forced A, cost c q = cost c xs ∧ value I xs ≤ value I q := by
  let ys := A.filter (fun z => decide (z ∈ xs))
  have eq (z : V) : z ∈ ys ↔ z ∈ xs := by
    simp only [ys,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨avail m,m⟩⟩
  have take : ys.Sublist A := List.filter_sublist
  obtain ⟨q,m,k,g⟩ := better I c forced nd take
    (fun z zm h => (eq z).mpr (must z zm h))
  have p := permutation (take.nodup nd) simple eq
  rw [same_visits I eq] at g
  exact ⟨q,m,k.trans (perm_sum (p.map c)),g⟩
end Orienteering.Knapsack
