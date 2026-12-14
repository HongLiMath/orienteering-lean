import Orienteering.GeneralWork
import Orienteering.KnapsackWork

/-! A separation of the operation counts. All prefix work is charged
only on branches actually opened by the screening computation. -/
namespace Orienteering.Adaptive
open Grid Strip Program
open General (count count_le count_ge)
variable {V : Type} (I : Instance V) [DecidableEq V]

abbrev PerStrip (V : Type) := V → V → Rat → State V → State V → Nat

def eachStrip (s t : V) (f : PerStrip V) :=
  count (queries I s t) fun p =>
    count (radii I) fun R =>
      count (states I) fun i => count (states I) (f p.1 p.2 R i)

def multiple (N k : Nat) := N*2 * (N*N * (space N * (space N * k)))

theorem each_bound (s t : V) (f : PerStrip V) {k : Nat} (h : ∀ a b R i j, f a b R i j ≤ k) :
    eachStrip I s t f ≤ multiple I.vertices.length k :=
  count_le (queries_le I s t) fun p _ =>
    count_le (radius_count I) fun R _ =>
      count_le (states_le I) fun i _ =>
        count_le (states_le I) fun j _ => h p.1 p.2 R i j

def screening : PerStrip V := fun a b R i j =>
  Incident.screenScans I (loc a b i) (loc a b j) R (available I a i j)

def fallback : PerStrip V := fun a b R i j =>
  if ready I a b R i j then 0 else Prefix.stripScans I a b R i j

theorem screening_bound (s t : V) :
    eachStrip I s t (screening I) ≤ multiple I.vertices.length (Incident.screenBound I.vertices.length) :=
  each_bound I s t _ fun _ _ _ _ _ => Incident.screen_bound I _ _ _ (List.length_filter_le _ _)

theorem fallback_bound (s t : V) :
    eachStrip I s t (fallback I) ≤
      multiple I.vertices.length (Prefix.stripBound I.vertices.length I.vertices.length) := by
  apply each_bound
  intro a b R i j
  rw [fallback]
  split
  · exact Nat.zero_le _
  exact Prefix.strip_bound I (Prefix.all_vertices I a R) _ _ _

theorem fallback_lower {s t u : V} (l : u ≠ s) (r : u ≠ t) {R : Rat}
    (inList : R ∈ radii I) (diam : ∀ v z, I.d v z ≤ R)
    (fail : ready I s u R .start .finish = false) :
    2^(I.vertices.length-1) ≤ eachStrip I s t (fallback I) := by
  have p : u ∈ pivots I s t := List.mem_filter.mpr ⟨I.complete _,decide_eq_true ⟨l,r⟩⟩
  have h : (s,u) ∈ queries I s t := List.mem_flatMap.mpr ⟨u,p,.head _⟩
  unfold eachStrip
  apply Nat.le_trans _ (count_ge h _)
  apply Nat.le_trans _ (count_ge inList _)
  apply Nat.le_trans _ (count_ge (all_states I .start) _)
  apply Nat.le_trans _ (count_ge (all_states I .finish) _)
  simp only [fallback,fail,Bool.false_eq_true,if_false,Prefix.stripScans,loc]
  exact Nat.le_trans (Prefix.large_at_diameter I s diam)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))

def compiled (s t : V) :=
  count (queries I s t) fun p => Program.scans (family I (D I) (size I) p.1 p.2)

def finalCharge (s t : V) (B : Rat) :=
  scanWork I s t B I.vertices.length
    (candidates I (walks (family I (D I) (size I))) s t)

def compiledBound (N : Nat) := N*2 * (graphCount N * scanBound (N+1) (m N))

theorem compiled_upper (s t : V) : compiled I s t ≤ compiledBound I.vertices.length := by
  apply count_le (queries_le I s t)
  intro p h
  obtain ⟨u,mem,choice⟩ := List.mem_flatMap.mp h
  obtain ⟨left,right⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
  rcases List.mem_cons.mp choice with rfl | h
  · exact scans I left.symm
  obtain rfl := List.mem_singleton.mp h
  exact scans I right

theorem final_upper (s t : V) (B : Rat) :
    finalCharge I s t B ≤ General.finalBound I.vertices.length :=
  (outer_bounds I _ (sizes I (D I) (size I) (Nat.le_refl _)) s t B).2.2.2

def fixedBound (N : Nat) :=
  multiple N (Incident.screenBound N) + compiledBound N + General.finalBound N

def work (s t : V) (B : Rat) :=
  eachStrip I s t (screening I) + compiled I s t + finalCharge I s t B + eachStrip I s t (fallback I)

theorem work_bound (s t : V) (B : Rat) :
    work I s t B ≤ fixedBound I.vertices.length + eachStrip I s t (fallback I) :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (screening_bound I s t) (compiled_upper I s t)) (final_upper I s t B)) _

theorem work_total (s t : V) (B : Rat) :
    work I s t B ≤ fixedBound I.vertices.length +
      multiple I.vertices.length (Prefix.stripBound I.vertices.length I.vertices.length) :=
  Nat.le_trans (work_bound I s t B) (Nat.add_le_add_left (fallback_bound I s t) _)

end Orienteering.Adaptive
