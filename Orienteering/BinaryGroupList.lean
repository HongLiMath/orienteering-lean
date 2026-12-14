import Orienteering.BinaryGroupChange

namespace Orienteering.Binary

namespace Movement
open Bits Growth Flow
open Discount (Group Zone Trip)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Motion)
variable {k m n b c j l i w H N P J D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L : Rat} {p q : Fraction}
    {x : V} {flags : List V} {A : V → Bool} {R : ZoneTable V}
    {qs es : List (V × V)} {job : Group V} {jobs : List (Group V)}
    {layout : Layout V} {π : Fraction × Fraction} {θ : Rat × Rat}
variable {r : Job V} {rs : List (Job V)} {U W : Motion V}

def glue (k : Nat) (u : Eval (Motion V)) (es : List (V × V)) (v : Eval (Motion V)) :=
  let z := Evaluation.attach u.out es v.out
  (⟨z.out,u.work+v.work+scale k*(z.work+6)⟩ : Eval _)

omit [DecidableEq V] in
theorem glue_spec {a d : Eval (Motion V)} {p q : Meter.Result (Motion V)}
    (ha : a.out = p.out ∧ a.work ≤ scale k*p.work+P)
    (hd : d.out = q.out ∧ d.work ≤ scale k*q.work+D) (es : List (V × V)) :
    let z := Evaluation.attach p.out es q.out
    (glue k a es d).out = z.out ∧
    (glue k a es d).work ≤ scale k*(p.work+q.work+z.work+6)+(P+D) := by
  obtain ⟨h,u⟩ := ha
  obtain ⟨e,v⟩ := hd
  simp only [glue,h,e,Nat.mul_add,true_and]
  omega

def groups (T : Tables V) (k b c l n j : Nat) (flags : List V) (x : V)
    (p : Fraction) (π : Fraction × Fraction) : List (Job V) → Eval (Motion V)
  | [] => ⟨⟨[],[],[]⟩,scale k⟩
  | r::rs =>
    let a := group T k b c l n j flags x p π r
    let d := groups T k b c l n j flags x p π rs
    glue k a [] d

theorem groups_spec (h : Data k T I B) (u : Holds c p L)
    (f : Forest.Flags k flags A) (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (sz : I.vertices.length ≤ n) (a : Paired (Specifies k) rs jobs)
    (e : (jobs.flatMap Group.qs).length ≤ l) (x : V) (j i : Nat) :
    let y := groups T k b c l n j flags x p π rs
    let z := Evaluation.moveGroups I A x θ.1 θ.2 L n l j i jobs
    y.out = z.out ∧
      y.work ≤ scale k*z.work+jobs.length*endpointsCost k b c I.vertices.length l n j := by
  induction a with
  | nil => exact ⟨rfl,by simp [groups,Evaluation.moveGroups]⟩
  | @cons r g rs gs z _ ih =>
    simp only [List.flatMap_cons,List.length_append] at e
    have t := group_spec h u f d pos ord sz z (by omega : g.qs.length ≤ l) x j i
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (gs.length*_)]
    exact glue_spec t (ih (by omega)) []
end Movement

end Orienteering.Binary
