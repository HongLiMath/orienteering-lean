import Orienteering.LandmarkOutput

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


include ok in
theorem menu_work (u v : V) (w : Rat) (n k : Nat) :
    menuWork I r u v w n k ≤ rangeBound I.vertices.length r.count r.precision n k := by
  have len : (solve I (localize I r u w) u v k).length ≤
      Refine.listBound I.vertices.length (2*k+1) := by
    rw [solve,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Refine.words_size I.vertices _)
  unfold rangeBound
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ len)
  rintro ⟨ys,⟨ts,us⟩,j⟩ h
  have count := single_work (valid_band ok u w) h
  change work r.count r.precision (ys,(ts,us),j) ≤
      rowBound I.vertices.length r.count r.precision (2*k+2) at count
  let pins := route u v ys
  have more := out_work I (setting I r u w pins) ok.pos u w pins (ts,us) n
  rw [options,visits_map]
  change work r.count r.precision (ys,(ts,us),j) +
    Param.visits units (proposals I u w (setting I r u w pins) pins (ts,us) n) ≤ _
  have le : sizeOfResult (ts,us) ≤ work r.count r.precision (ys,(ts,us),j) :=
    Nat.le_add_right _ _
  omega

def allWork (I : Instance V) (A : V → Bool) (lam : Rat) (x u v : V) (w : Rat) (n k : Nat) :=
  Param.visits (fun ps =>
    let J := screen I x u w ps
    menuWork J (base J A lam u w) u v w n k) (words I.vertices 418)

def allBound (n k N : Nat) :=
  Refine.listBound N 418 * rangeBound N (N+1) (rate N) n k

theorem all_work (fixed : A x) (pos : 0 ≤ lam) (nn : 0 ≤ w) (I : Instance V)
    (u v : V) (n k : Nat) :
    allWork I A lam x u v w n k ≤ allBound n k I.vertices.length := by
  unfold allBound
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (Refine.words_size I.vertices 418))
  intro ps _
  exact menu_work (valid_screen fixed pos nn I u ps) u v w n k

end Orienteering.Discount.Landmark
