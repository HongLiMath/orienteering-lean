import Orienteering.LeafMeasure
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

variable {U : Type} {xs' : List U} {g : U → Result Bool}

def spanWork (n w : Nat) := n*(w+5)+1

theorem span_poly {a c : Nat → Nat} (a₀ : Poly a) (c₀ : Poly c) :
    Poly (fun n => spanWork (a n) (c n)) :=
  (a₀.times (c₀.plus (Poly.constant 5))).plus (Poly.constant 1)

def selectAll (g : U → Result Bool) : List U → Result (List U)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := g x
    let z := selectAll g xs
    ⟨if a.out then x::z.out else z.out,a.work+z.work+5⟩

def checkAll (g : U → Result Bool) : List U → Result Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let a := g x
    let z := checkAll g xs
    ⟨a.out && z.out,a.work+z.work+5⟩

theorem select_out (g : U → Result Bool) (xs : List U) :
    (selectAll g xs).out = xs.filter (fun x => (g x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [selectAll,List.filter_cons,ih]

theorem check_out (g : U → Result Bool) (xs : List U) :
    (checkAll g xs).out = xs.all (fun x => (g x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [checkAll,List.all_cons,ih]

theorem select_work (len : xs'.length ≤ n) (cost : ∀ x, (g x).work ≤ k) :
    (selectAll g xs').work ≤ spanWork n k := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right (k+5) len) 1
  refine Nat.le_trans ?_ le
  clear len le
  induction xs' with
  | nil => simp [selectAll]
  | cons x xs ih =>
    simp only [selectAll,List.length_cons,Nat.succ_mul]
    have := cost x
    omega

theorem check_work (len : xs'.length ≤ n) (cost : ∀ x, (g x).work ≤ k) :
    (checkAll g xs').work ≤ spanWork n k := by
  have eq : (checkAll g xs').work = (selectAll g xs').work := by
    clear len
    induction xs' with
    | nil => rfl
    | cons x xs ih => simp only [selectAll,checkAll,ih]
  rw [eq]
  exact select_work len cost

def first (g : U → Result Bool) (xs : List U) : Result (Option U) :=
  let a := selectAll g xs
  ⟨a.out.head?,a.work+2⟩

theorem first_out (g : U → Result Bool) (xs : List U) :
    (first g xs).out = xs.find? (fun x => (g x).out) := by
  simp only [first,select_out]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (g x).out <;> simp [List.find?,h,ih]

/-- Mask queries are charged at j units each. Compare a candidate
edge to the boundary using two membership scans and two mask calls. -/
def onBoundary (j : Nat) (xs : List V) (p : V → Bool) (e : V × V) : Result Bool :=
  let a := member e.1 xs
  let b := member e.2 xs
  ⟨a.out && b.out && p e.1 && !p e.2,a.work+b.work+2*j+8⟩

theorem edge_out (j : Nat) (xs : List V) (p : V → Bool) (e : V × V) :
    (onBoundary j xs p e).out = decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ p e.1 = true ∧ ¬ p e.2 = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [onBoundary,Bool.and_eq_true,member_iff,decide_eq_true_eq]
  simp [and_assoc]

def leaf (j : Nat) (es : Pairs V) (xs : List V) (p : V → Bool) : Result Bool :=
  let b := selectAll (onBoundary j xs p) (es ++ es.map Prod.swap)
  ⟨alone b.out,b.work+12*es.length+6*b.out.length+6⟩

theorem leaf_out (j : Nat) (es : Pairs V) (xs : List V) (p : V → Bool) :
    (leaf j es xs p).out = eligible es xs p := by
  simp only [leaf,select_out,edge_out,eligible,boundaryList]

def leafWork (n j : Nat) := spanWork (n+n) (4*n+2*j+10)+12*n+6*(n+n)+6

theorem leaf_work (es : Pairs V) (he : es.length ≤ n) (hx : xs.length ≤ n) (j : Nat) (p : V → Bool) :
    (leaf j es xs p).work ≤ leafWork n j := by
  have ds : (es ++ es.map Prod.swap).length ≤ n+n := by simp; omega
  have len : (selectAll (onBoundary j xs p) (es ++ es.map Prod.swap)).out.length ≤ n+n := by
    rw [select_out]
    exact Nat.le_trans (List.length_filter_le ..) ds
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (select_work ds ?_)
    (Nat.mul_le_mul_left _ he)) (Nat.mul_le_mul_left _ len)) _
  intro e
  have := member_work e.1 xs
  have := member_work e.2 xs
  simp only [onBoundary]
  omega

end Orienteering.Growth.Param.Wood.Measure
