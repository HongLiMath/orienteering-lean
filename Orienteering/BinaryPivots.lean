import Orienteering.BinaryArm

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {I : Instance V} {a y₀ : V} [DecidableEq V] {b : Nat} {σ : Calibration.Choice}


structure Pair (V : Type) where
  pivot : V
  left : List (DP.Graph V)
  right : List (DP.Graph V)

def panels (I : Instance V) (s t : V) (us : List V) :=
  us.map fun u => Pair.mk u (graphs I s u) (graphs I u t)

def atPivot (k N : Nat) (s t : V) (p : Pair V) :=
  let l := batch k s p.pivot p.left
  let r := batch k p.pivot t p.right
  let paths := l.out.map (fun xs => xs++[p.pivot]) ++ r.out.map (fun xs => p.pivot::xs)
  let cost := l.work+r.work+8*(N+2)*(l.out.length+r.out.length+1)
  (⟨paths,cost⟩ : Eval _)

def gatherPivots (k N : Nat) (s t : V) : List (Pair V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let z := atPivot k N s t p
    let w := gatherPivots k N s t ps
    ⟨z.out++w.out,z.work+w.work+4*(z.out.length+1)⟩

def pivotCost (N b : Nat) :=
  let u := armCount N + armCount N + 1
  armCost N b + armCost N b + 8*(N+2)*u + 4*u

theorem pivot_spec (h : Raw b I) (s t : V) (us : List V) (sub : us ⊆ pivots I s t) :
    let N := I.vertices.length
    let z := gatherPivots (outerWidth Calibration.choice N b) N s t (panels I s t us)
    z.out = (play I (produce Calibration.choice I) s t us).out ∧
    z.work ≤ us.length*pivotCost N b+1 := by
  induction us with
  | nil => simp [panels,gatherPivots,play]
  | cons u us ih =>
    have m := sub (List.mem_cons_self (a := u))
    obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨e,w,p⟩ := arm_spec h l.symm
    obtain ⟨f,v,q⟩ := arm_spec h r
    obtain ⟨tail,c⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    let N := I.vertices.length
    have count := Nat.add_le_add_right (Nat.add_le_add p q) 1
    have pay := Nat.mul_le_mul_left (8*(N+2)) count
    have eq : panels I s t (u::us) =
        ⟨u,graphs I s u,graphs I u t⟩::panels I s t us := rfl
    constructor
    · simp only [eq,gatherPivots,atPivot,e,f,tail,play]
      rfl
    · simp only [eq,gatherPivots,atPivot,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul us.length]
      simp only [pivotCost] at c ⊢
      dsimp only [N] at pay
      omega

end Orienteering.Binary
