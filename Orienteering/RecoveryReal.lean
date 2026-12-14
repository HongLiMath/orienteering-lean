import Orienteering.RecoveryPath
import Orienteering.LeafPromotion

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}

open Param Completion Param.Wood.Measure Carve.Band.Boundary
variable {fs : List (Frame V)}

def accept (t : Index V) (xs : List V) (e : V × V) : Result Bool :=
  let a := member e.1 xs
  let b := member e.2 xs
  let i := lookup e.1 t.names
  let j := lookup e.2 t.names
  ⟨a.out && b.out && decide (i.out ≠ j.out),a.work+b.work+i.work+j.work+10⟩

theorem accept_eq (t : Index V) (xs : List V) (e : V × V) :
    (accept t xs e).out = decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ t.wood.name e.1 ≠ t.wood.name e.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accept,Index.wood,Bool.and_eq_true,member_iff,decide_eq_true_eq,and_assoc]

theorem accept_le {t : Index V} (len : t.names.length ≤ n) (hx : xs.length ≤ n) (e : V × V) :
    (accept t xs e).work ≤ 10*n+14 := by
  have a := member_work e.1 xs
  have b := member_work e.2 xs
  have i := lookup_bound e.1 t.names
  have j := lookup_bound e.2 t.names
  simp only [accept]
  omega

def actual (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    Result (Pairs V) :=
  let a := build I ⟨[],[]⟩ H
  let b := build I a.out (Growth.links fs)
  let c := selectAll (accept a.out xs) b.out.edges
  ⟨c.out,a.work+b.work+5*fs.length+4+c.work⟩

theorem actual_eq (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    (actual I H fs xs).out = real I H fs xs := by
  have seedEq : (build I ⟨[],[]⟩ H).out.wood = seed I H := build_eq I ⟨[],[]⟩ H
  have edges := congrArg Wood.links (complete_eq I H fs)
  change (build I (build I ⟨[],[]⟩ H).out (Growth.links fs)).out.edges = _ at edges
  simp only [actual,select_out,accept_eq,edges,seedEq,real]

def actualCost (n : Nat) := completeCost n + spanWork n (10*n+14)

theorem actual_le (hi : I.vertices.length ≤ n) (hh : H.length+fs.length ≤ n)
    (hx : xs.length ≤ n) : (actual I H fs xs).work ≤ actualCost n := by
  have size := (build_le I ⟨[],[]⟩ H hi (Nat.zero_le _)).1
  let a := build I ⟨[],[]⟩ H
  let b := build I a.out (Growth.links fs)
  have edges : b.out.edges.length ≤ n := by
    change (complete I H fs).out.links.length ≤ n
    rw [complete_eq]
    have h := Wood.scan_length I (Wood.empty V) H
    change (seed I H).links.length ≤ 0+H.length at h
    exact Nat.le_trans (Wood.scan_length I (seed I H) (Growth.links fs))
      (Nat.le_trans (Nat.add_le_add (by simpa using h) (List.length_filterMap_le ..)) hh)
  exact Nat.add_le_add (complete_le (I:=I) (H:=H) (fs:=fs) hi (by omega) (by omega))
    (select_work edges (accept_le size hx))

def recover (I : Instance V) (x y : V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :=
  let es := actual I H fs xs
  let z := path I x y H es.out
  (⟨z.out,es.work+z.work+3⟩ : Result _)

theorem recover_eq (I : Instance V) (x y : V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    (recover I x y H fs xs).out =
    (plan I (I.d x) x y [] 0 [] H).choose I xs (real I H fs xs) := by
  simp only [recover,actual_eq]
  exact path_eq _ _ _ _ _ xs

def recoverCost (n : Nat) := actualCost n + pathCost n + 3

theorem recover_le (hi : I.vertices.length ≤ n) (hh : H.length+fs.length ≤ n)
    (hx : xs.length ≤ n) (x y : V) : (recover I x y H fs xs).work ≤ recoverCost n :=
  Nat.add_le_add_right (Nat.add_le_add (actual_le hi hh hx)
    (path_le hi (by omega) (by rw [actual_eq]; exact Nat.le_trans (real_bound ..) hh) x y)) _

theorem recover_poly {f : Nat → Nat} (h : Poly f) : Poly (fun n => recoverCost (f n)) := by
  have a := span_poly h (((constant 10).times h).plus (constant 14))
  exact (((complete_poly h).plus a).plus (path_poly h)).plus (constant 3)

end Orienteering.Discount.Recovery
