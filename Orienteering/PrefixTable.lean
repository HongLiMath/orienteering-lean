import Orienteering.Frontier

namespace Orienteering.Prefix
open Grid Strip
variable {V : Type} (I : Instance V)

structure Row (V : Type) where
  last : V
  top : V
  visits : List V

def start (x : V) : Row V := ⟨x,x,[x]⟩

def advance (a : V) (q : Row V) (z : V) : Row V :=
  ⟨z,higher I a q.top z,q.visits++[z]⟩

def width (m : Nat) := (Strip.cap m + 1)*m
def quantum (R : Rat) := unit I R / (size I : Rat)
def ceiling (R : Rat) := (width (size I) : Rat)*quantum I R

theorem quantum_eq (R : Rat) : (size I : Rat)*quantum I R = unit I R := by
  have pos : 0 < (size I : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt pos)

theorem quantum_nonneg {R : Rat} (pos : 0 ≤ R) : 0 ≤ quantum I R := by
  have hn : 0 < (size I : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  apply Rat.not_lt.mp
  intro lt
  have bad := Rat.mul_lt_mul_of_pos_right lt hn
  rw [Rat.zero_mul,Rat.mul_comm,quantum_eq] at bad
  exact Rat.not_le.mpr bad (unit_pos I pos)

theorem ceiling_eq (R : Rat) :
    ceiling I R = (size I : Rat)*(12*R) + unit I R := by
  rw [ceiling,width,Rat.natCast_mul,Rat.mul_assoc,quantum_eq,Rat.natCast_add,Rat.add_mul,
    Strip.capacity]
  grind

theorem enough {R : Rat} (pos : 0 ≤ R) {a : V} {vs : List V} {k : Nat}
    (lim : Limited I a R vs) (sm : Small I a R vs) (nd : vs.Nodup)
    (le : k ≤ size I) [DecidableEq V] :
    along I.d vs + (k : Rat)*quantum I R ≤ ceiling I R := by
  have sz : vs.length ≤ size I :=
    Nat.le_succ_of_le (nodup_bound _ _ nd (fun _ _ => I.complete _))
  have l := (small_bound pos lim sm).2
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr sz)
    (show 0 ≤ 12*R by grind)
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (quantum_nonneg I pos)
  rw [quantum_eq] at r
  rw [ceiling_eq]
  grind

theorem along_nonneg (vs : List V) : 0 ≤ along I.d vs := by
  induction vs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    cases xs with
    | nil => exact Rat.le_refl
    | cons y ys =>
      rw [along]
      have := I.nonneg x y
      grind

variable [DecidableEq V]
abbrev Key (V : Type) := V × V × List V × Nat

def key (a : V) (R : Rat) (q : Row V) : Key V :=
  (q.last, q.top, mask I a R q.top q.visits,
   up (quantum I R) (along I.d q.visits) (width (size I)))

def ok (a : V) (R : Rat) (q : Row V) : Bool :=
  fits I a R q.top q.visits && decide (along I.d q.visits ≤ ceiling I R)

def score (q : Row V) := value I q.visits

def expand (a : V) (A : List V) (ps : List (Row V)) :=
  ps ++ ps.flatMap fun q => A.map (advance I a q)

def next (a : V) (R : Rat) (A : List V) (ps : List (Row V)) :=
  Frontier.trim (key I a R) (score I) ((expand I a A ps).filter (ok I a R))

def table (a : V) (R : Rat) (A : List V) (x : V) : Nat → List (Row V)
  | 0 => [start x]
  | k+1 => next I a R A (table a R A x k)

theorem next_sub {a : V} {R : Rat} {A : List V} {ps : List (Row V)} {q : Row V}
    (m : q ∈ next I a R A ps) : q ∈ expand I a A ps ∧ ok I a R q = true :=
  List.mem_filter.mp (Frontier.trim_mem _ _ m)

theorem keep {a : V} {R : Rat} {A : List V} {ps : List (Row V)} {q : Row V}
    (pos : 0 ≤ R) (m : q ∈ expand I a A ps)
    (fit : fits I a R q.top q.visits = true) (bound : along I.d q.visits ≤ ceiling I R) :
    ∃ r ∈ next I a R A ps, r.last = q.last ∧ r.top = q.top ∧
      Agree I a R q.top r.visits q.visits ∧ value I q.visits ≤ value I r.visits ∧
      along I.d r.visits ≤ along I.d q.visits + quantum I R := by
  have qual : ok I a R q = true := by simp [ok,fit,bound]
  obtain ⟨r,rm,eq,val⟩ := Frontier.best (key I a R) (score I)
    (List.mem_filter.mpr ⟨m,qual⟩)
  have good := (next_sub I rm).2
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at good
  simp only [key,Prod.mk.injEq] at eq
  obtain ⟨l,t,mask',cost⟩ := eq
  refine ⟨r,rm,l,t,?_,val,?_⟩
  · rw [t] at mask' good
    exact agree_of_key good.1 fit mask'
  · have nonneg := quantum_nonneg I pos
    have price := (up_spec nonneg (along_nonneg I r.visits) (width (size I)) good.2).1
    rw [cost] at price
    exact Rat.le_trans price (up_spec nonneg (along_nonneg I q.visits) (width (size I)) bound).2.1

end Orienteering.Prefix
