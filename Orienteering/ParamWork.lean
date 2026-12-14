import Orienteering.ParamCount

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

/-! Charge the lists inspected in an event search, the comparisons examined
in a narrowing round, and the probe triggered by an internal breakpoint.
All replay and oracle calls use the same event routine. -/
def eventScans (I : Instance V) (s : State V) :=
  I.vertices.length*I.vertices.length + I.vertices.length + (offers I s).length

def scans (I : Instance V) (s : State V) (t : Rat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    eventScans I s +
      match next I s with
      | none => 0
      | some o => if o.1 ≤ t then scans I (step I s o) (t-o.1) k else 0

def replayScans (I : Instance V) (p : Cursor V) : Nat → Nat
  | 0 => 0
  | k+1 => replayScans I p k + eventScans I (replay I p k).state

def evaluation (I : Instance V) (A : V → Bool) (t u : Rat) :=
  1 + scans I (start I A u) t (3*I.vertices.length)

def narrowWork (test : Rat → Bool) (charge : Rat → Nat) (w : Range) : List Rat → Nat
  | [] => 0
  | x :: xs => (1 + if In w x then charge x else 0) + narrowWork test charge (trim test w x) xs

def searchWork (I : Instance V) (A : V → Bool) (t : Rat) (test : Rat → Bool) (w : Range) :
    Nat → Nat
  | 0 => 0
  | k+1 =>
    let b := search I A t test w k
    let p := firstPoint b
    let q := secondPoint b
    let rs := intercepts I b (execute I A t k p) (execute I A t k q)
    searchWork I A t test w k +
      ((replayScans I ⟨start I A p,t⟩ k + replayScans I ⟨start I A q,t⟩ k) +
        narrowWork test (evaluation I A t) b rs)

def switchWork (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (high : Rat) :=
  let test := ask I A t e
  let charge := evaluation I A t
  charge 0 + charge high +
    if test 0 || !test high then 0 else
      let w := Range.mk 0 high
      let n := 3*I.vertices.length
      searchWork I A t test w n + charge (firstPoint (search I A t test w n))

def eventBound (n : Nat) := n*n + n + (n*n + n)
def evalBound (n : Nat) := 1 + 3*n*eventBound n
def roundBound (n : Nat) :=
  evalBound n + evalBound n + (termCount n * termCount n) * (1 + evalBound n)
def switchBound (n : Nat) :=
  evalBound n + evalBound n + (3*n*roundBound n + evalBound n)

variable {n k : Nat}

theorem event_bound (size : I.vertices.length ≤ n) (s : State V) :
    eventScans I s ≤ eventBound n := by
  have links : (I.vertices.flatMap (fun x => I.vertices.filterMap (link I s x))).length ≤ n*n :=
    Nat.le_trans (flat_bound (k := n) (fun _ _ => Nat.le_trans (List.length_filterMap_le _ _) size))
      (Nat.mul_le_mul_right _ size)
  rw [eventScans,offers,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul size size) size)
    (Nat.add_le_add links (Nat.le_trans (List.length_filterMap_le _ _) size))

theorem scan_bound (size : I.vertices.length ≤ n) (s : State V) (t : Rat) (k : Nat) :
    scans I s t k ≤ k * eventBound n := by
  induction k generalizing s t with
  | zero => simp [scans]
  | succ k ih =>
    have a := event_bound size s
    rw [scans,Nat.succ_mul]
    split
    · omega
    · next o e =>
      have := ih (step I s o) (t-o.1)
      split <;> omega

theorem replay_bound (size : I.vertices.length ≤ n) (p : Cursor V) (k : Nat) :
    replayScans I p k ≤ k * eventBound n := by
  induction k with
  | zero => simp [replayScans]
  | succ k ih =>
    rw [replayScans,Nat.succ_mul]
    exact Nat.add_le_add ih (event_bound size _)

theorem evaluation_bound (size : I.vertices.length ≤ n) (A : V → Bool) (t z : Rat) :
    evaluation I A t z ≤ evalBound n :=
  Nat.add_le_add_left (Nat.le_trans (scan_bound size _ _ _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size))) _

theorem narrow_bound (test : Rat → Bool) {g : Rat → Nat} (le : ∀ x, g x ≤ n)
    (w : Range) (rs : List Rat) : narrowWork test g w rs ≤ rs.length * (1+n) := by
  induction rs generalizing w with
  | nil => simp [narrowWork]
  | cons a rs ih =>
    have := le a
    specialize ih (trim test w a)
    rw [narrowWork,List.length_cons,Nat.succ_mul]
    split <;> omega

theorem search_bound (size : I.vertices.length ≤ n) (A : V → Bool) (t : Rat)
    (test : Rat → Bool) (w : Range) (le : k ≤ 3*n) :
    searchWork I A t test w k ≤ k * roundBound n := by
  induction k with
  | zero => simp [searchWork]
  | succ k ih =>
    rw [searchWork,Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega)) ?_
    have rep (c : Cursor V) : replayScans I c k ≤ evalBound n := by
      have b := Nat.le_trans (replay_bound size c k)
        (Nat.mul_le_mul_right _ (show k ≤ 3*n by omega))
      unfold evalBound
      omega
    exact Nat.add_le_add (Nat.add_le_add (rep _) (rep _))
      (Nat.le_trans (narrow_bound _ (evaluation_bound size _ _) _ _)
        (Nat.mul_le_mul_right _ (comparisons size _ _ _)))

theorem switch_bound (size : I.vertices.length ≤ n) (A : V → Bool) (t : Rat)
    (e : Test V) (high : Rat) :
    switchWork I A t e high ≤ switchBound n := by
  unfold switchWork switchBound
  refine Nat.add_le_add (Nat.add_le_add (evaluation_bound size ..) (evaluation_bound size ..)) ?_
  split
  · exact Nat.zero_le _
  have le := Nat.mul_le_mul_left 3 size
  exact Nat.add_le_add (Nat.le_trans (search_bound size _ _ _ _ le) (Nat.mul_le_mul_right _ le))
    (evaluation_bound size ..)

open Poly

theorem event_poly : Poly eventBound := (square.plus input).plus (square.plus input)

theorem eval_poly : Poly evalBound :=
  (constant 1).plus (((constant 3).times input).times event_poly)

theorem round_poly : Poly roundBound :=
  (eval_poly.plus eval_poly).plus ((term_poly.times term_poly).times ((constant 1).plus eval_poly))

theorem switch_poly : Poly switchBound :=
  (eval_poly.plus eval_poly).plus ((((constant 3).times input).times round_poly).plus eval_poly)

end Orienteering.Growth.Param
