import Orienteering.BandFieldPeak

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
namespace Metered
open Refine Poly
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}

def task (j : Job) (l d η : Rat) (m : Nat) :=
  @PriceGrid.collect j.U j.eq j.data j.keep l d η m

def concatenate (l d η : Rat) (m : Nat) :
    List Job → Meter.Result (List Rat)
  | [] => ⟨[],1⟩
  | j::js =>
    let r := task j l d η m
    let t := concatenate l d η m js
    ⟨r.out++t.out,r.work+2*r.out.length+8+t.work⟩

theorem task_eq (j : Job) (l d η : Rat) (m : Nat) :
    (task j l d η m).out = j.points l d η m :=
  @PriceGrid.collect_eq j.U j.eq j.data j.keep l d η m

theorem concatenate_eq (l d η : Rat) (m : Nat) (jobs : List Job) :
    (concatenate l d η m jobs).out = jobs.flatMap fun j => j.points l d η m := by
  induction jobs with
  | nil => rfl
  | cons j js ih => simp only [concatenate,List.flatMap_cons,task_eq,ih]

def scanCost (n : Nat) := oneCost n+2*pointCount n+8

theorem scan_poly : Poly scanCost :=
  (oneCost_poly.plus ((constant 2).times point_poly)).plus (constant 8)

theorem concatenate_le (tick : m ≤ n) (pos : 0 ≤ l) (d η : Rat)
    (ord : ∀ j ∈ jobs, j.data.vertices.length ≤ n) :
    (concatenate l d η m jobs).work ≤ jobs.length * scanCost n + 1 := by
  induction jobs with
  | nil => simp [concatenate]
  | cons j js ih =>
    obtain ⟨h,sub⟩ := List.forall_mem_cons.mp ord
    specialize ih sub
    have len : (task j l d η m).out.length ≤ pointCount n := by
      rw [task_eq]
      exact @point_count j.U j.eq j.data n m h tick j.keep _ _ _
    have cost : (task j l d η m).work ≤ oneCost n :=
      @one_le j.U n j.data j.eq l m h tick j.keep pos d η
    simp only [concatenate,List.length_cons,Nat.succ_mul]
    unfold scanCost at ih ⊢
    omega

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
