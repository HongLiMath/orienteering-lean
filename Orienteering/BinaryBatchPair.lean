import Orienteering.BinarySolveBatches

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}

variable {J₀ : Tables (Node V (stepsize Calibration.choice))}
    {inputs : List Fraction} {prices : List Rat}
    {nets : List (Program.Network V)} {copies₀ : List (Net V)}
variable {S₀ : Refined V}

structure BatchPair (V : Type) where
  pivot : V
  left : List (Batch Calibration.choice V)
  right : List (Batch Calibration.choice V)

def allBatches (I : Instance V) (s t : V) (us : List V) :=
  us.map fun u => BatchPair.mk u (batches Calibration.choice I s u) (batches Calibration.choice I u t)

def solvePivot (T : Tables V) (S : Refined V) (k N : Nat) (s t : V) (p : BatchPair V) :=
  let l := solveBatches T S N k s p.pivot p.left
  let r := solveBatches T S N k p.pivot t p.right
  let paths := l.out.map (fun xs => xs++[p.pivot]) ++ r.out.map (fun xs => p.pivot::xs)
  let cost := l.work+r.work+8*(N+2)*(l.out.length+r.out.length+1)
  (⟨paths,cost⟩ : Eval _)

def solvePivots (T : Tables V) (S : Refined V) (k N : Nat) (s t : V) : List (BatchPair V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let z := solvePivot T S k N s t p
    let w := solvePivots T S k N s t ps
    ⟨z.out++w.out,z.work+w.work+4*(z.out.length+1)⟩

def pivotBatchCost (N b : Nat) :=
  let u := armCount N + armCount N + 1
  solveBatchCost N b + solveBatchCost N b + 8*(N+2)*u + 4*u

theorem Data.solve_pivots (h : Data b T I B) (a : SubData b S₀ I) (s t : V) (us : List V) (sub : us ⊆ pivots I s t) :
    let N := I.vertices.length
    let z := solvePivots T S₀ b N s t (allBatches I s t us)
    z.out = (play I (produce Calibration.choice I) s t us).out ∧
    z.work ≤ us.length*pivotBatchCost N b+1 := by
  induction us with
  | nil => simp [allBatches,solvePivots,play]
  | cons u us ih =>
    have m := sub (List.mem_cons_self (a := u))
    obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨e,w,p⟩ := h.solve_batches a l.symm
    obtain ⟨f,v,q⟩ := h.solve_batches a r
    obtain ⟨tail,c⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    let N := I.vertices.length
    have count := Nat.add_le_add_right (Nat.add_le_add p q) 1
    have pay := Nat.mul_le_mul_left (8*(N+2)) count
    have eq : allBatches I s t (u::us) =
        ⟨u,batches Calibration.choice I s u,batches Calibration.choice I u t⟩::allBatches I s t us := rfl
    constructor
    · simp only [eq,solvePivots,solvePivot,e,f,tail,play]
      rfl
    · simp only [eq,solvePivots,solvePivot,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul us.length]
      simp only [pivotBatchCost] at c ⊢
      dsimp only [N] at pay
      omega


end Orienteering.Binary
