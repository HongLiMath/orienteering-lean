import Orienteering.BandSpliceSize

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

open Refine Poly

def inspect (p : Pairs V × Pairs V) := 1 + p.1.length + p.2.length

def editBound (b n : Nat) := 1+(b+n+2)+(b+n+2)

omit [DecidableEq V] in
theorem edit_inspect {b : Nat} {p : Pairs V × Pairs V}
    (lim : es.length + ds.length + vs.length ≤ b)
    (m : p ∈ edits ds z es u vs) : p.1.length ≤ b ∧ p.2.length ≤ b+1 := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with rfl|a
    · simp only [List.length_append,List.length_cons] at lim ⊢
      omega
    refine ih ?_ a
    simp only [List.length_append,List.length_cons,List.length_nil] at lim ⊢
    omega

omit [DecidableEq V] in
theorem loop_inspect {b : Nat} {p : Pairs V × Pairs V}
    (arcs : H.length ≤ b) (len : vs.length ≤ n) (m : p ∈ loop H u vs) :
    inspect p ≤ editBound b n := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [loop,List.mem_cons] at m
    rw [inspect,editBound]
    rcases m with rfl|a
    · simp only [Virtual.extend,List.length_append,List.length_cons,List.length_nil]
      omega
    have c := edit_inspect (b:=b+n) (m:=a) (by
      simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
      omega)
    omega

/-- Count both runs of the flow routine, membership tests in the
left arc list, the successive arc lists supplied to promotion and the
number of candidates that are mapped back to the original vertices. -/
def pairWork (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : Pairs V) (p : Rat × Rat) :=
  let J := focused I x M
  let A := mark x y x y ds
  let Z := zoneOf M A
  let H := arcs (solve J x A p.1 Z ds h)
  let H' := arcs (solve J x A p.2 Z ds h)
  let vs := order J x y A H H' p.2
  1 + effort J x A Z ds h p.1 + effort J x A Z ds h p.2 +
    (rightWalk J x y A H' p.2).length * (1+H.length) + I.vertices.length +
    Param.visits (fun u => Param.visits inspect (loop H u vs)) (I.vertices.filter A) +
    (atPair I x y M h ds p).length

def pairBound (k h n : Nat) :=
  let b := effortBound k h n
  1+b+b+n*(1+b)+n+n*(n*editBound b n)+n*(n*n)

omit [DecidableEq V] in
theorem loop_length (H : Pairs V) (u : V) (vs : List V) : (loop H u vs).length = vs.length := by
  cases vs with
  | nil => rfl
  | cons v vs => rw [loop,List.length_cons,edits_size,List.length_cons]

theorem work_pair (legal : (zoneOf M (mark x y x y ds)).Legal ds)
    (acc : 0 < h) (cap : ds.length ≤ 2*k+1)
    (lp : 0 ≤ l) (rp : 0 ≤ r) (I : Instance V) :
    pairWork I x y M h ds (l,r) ≤ pairBound k h I.vertices.length := by
  let J := focused I x M
  let A := mark x y x y ds
  let Z := zoneOf M A
  let H := arcs (solve J x A l Z ds h)
  let H' := arcs (solve J x A r Z ds h)
  let vs := order J x y A H H' r
  have left := effort_le (J:=J) (mark_start x y x y ds) lp acc legal cap
  have right := effort_le (J:=J) (mark_start x y x y ds) rp acc legal cap
  have arcs : H.length ≤ effortBound k h I.vertices.length := by
    refine Nat.le_trans ?_ left
    unfold effort
    dsimp only
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  have len : vs.length ≤ I.vertices.length := order_size ..
  have rwlen : (rightWalk J x y A H' r).length ≤ I.vertices.length :=
    nodup_bound _ _ (tidy_proper x y _).1 (fun {_} _ => I.complete _)
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left left 1) right)
    (Nat.mul_le_mul rwlen (Nat.add_le_add_left arcs 1))) (Nat.le_refl _)) ?_)
    (pair_size I x y M h ds r lp)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  intro u _
  have le : (loop H u vs).length ≤ I.vertices.length := by rw [loop_length]; exact len
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ le)
  exact fun p m => loop_inspect arcs len m

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
