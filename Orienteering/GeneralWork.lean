import Orienteering.General
import Orienteering.PrefixWork

/-! Separate counts for filling prefix tables, evaluating compiled
networks, and scanning the final candidates. One construction is shared
by all scale guesses at a fixed radius, as in Program.family. -/
namespace Orienteering.General
open Grid Strip Program
variable {V : Type}

def count {A : Type} (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem count_le {A : Type} {xs : List A} {f : A → Nat} {n k : Nat}
    (l : xs.length ≤ n) (b : ∀ x ∈ xs, f x ≤ k) : count xs f ≤ n*k := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  clear l
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp b
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add one (ih rest)

theorem count_ge {A : Type} {xs : List A} {x : A} (m : x ∈ xs) (f : A → Nat) :
    f x ≤ count xs f := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

variable (I : Instance V) [DecidableEq V]

def generation (a b : V) : Nat := count (radii I) fun R =>
  count (states I) fun i => count (states I) (Prefix.stripScans I a b R i)

def genBound (N : Nat) := N*N * (space N * (space N * Prefix.stripBound N N))

theorem gen_upper (a b : V) : generation I a b ≤ genBound I.vertices.length :=
  count_le (radius_count I) fun R _ =>
    count_le (states_le I) fun i _ =>
      count_le (states_le I) fun j _ =>
        Prefix.strip_bound I (Prefix.all_vertices I a R) b i j

theorem gen_lower (a b : V) : 2^(I.vertices.length - 1) ≤ generation I a b := by
  obtain ⟨R,hm,h⟩ := Prefix.strip_lower I a b
  unfold generation
  apply Nat.le_trans _ (count_ge hm _)
  apply Nat.le_trans _ (count_ge (all_states I .start) _)
  exact Nat.le_trans h (count_ge (all_states I .finish) _)

def allTables (s t : V) := count (queries I s t) fun p =>
  generation I p.1 p.2 + Program.scans (family I (D I) (size I) p.1 p.2)

def tablesBound (N : Nat) := N*2 * (genBound N + graphCount N * scanBound (N+1) (m N))

theorem tables_upper (s t : V) : allTables I s t ≤ tablesBound I.vertices.length := by
  apply count_le (queries_le I s t)
  intro p h
  obtain ⟨u,mem,choice⟩ := List.mem_flatMap.mp h
  obtain ⟨left,right⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
  rcases List.mem_cons.mp choice with rfl | h
  · exact Nat.add_le_add (gen_upper I _ _) (scans I left.symm)
  obtain rfl := List.mem_singleton.mp h
  exact Nat.add_le_add (gen_upper I _ _) (scans I right)

theorem tables_lower {s t u : V} (l : u ≠ s) (r : u ≠ t) :
    2^(I.vertices.length - 1) ≤ allTables I s t := by
  have p : u ∈ pivots I s t := List.mem_filter.mpr ⟨I.complete _,decide_eq_true ⟨l,r⟩⟩
  have h : (s,u) ∈ queries I s t := List.mem_flatMap.mpr ⟨u,p,.head _⟩
  unfold allTables
  apply Nat.le_trans _ (count_ge h _)
  exact Nat.le_trans (gen_lower I s u) (Nat.le_add_right _ _)

def finalCharge (s t : V) (B : Rat) :=
  scanWork I s t B I.vertices.length
    (candidates I (walks (family I (D I) (size I))) s t)

def finalBound (N : Nat) :=
  let k := graphCount N * (columns (N+1)+1)
  N * (k+k) * scanCharge N (N+1)

theorem final_upper (s t : V) (B : Rat) :
    finalCharge I s t B ≤ finalBound I.vertices.length :=
  (outer_bounds I _ (sizes I (D I) (size I) (Nat.le_refl _)) s t B).2.2.2

theorem bounds (s t : V) (B : Rat) :
    allTables I s t + finalCharge I s t B ≤
      tablesBound I.vertices.length + finalBound I.vertices.length :=
  Nat.add_le_add (tables_upper I s t) (final_upper I s t B)

end Orienteering.General
