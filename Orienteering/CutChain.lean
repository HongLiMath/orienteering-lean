import Orienteering.CutStairs
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}


omit [DecidableEq V] in
theorem load_nn (ds : List (Atom V)) (v w : V) :
    0 ≤ load ds (v,w) := total_nonneg _
  (fun a _ => Rat.mul_nonneg (across_bounds v w a.cell).1 a.nonneg)

omit [DecidableEq V] in
theorem load_symm (ds : List (Atom V)) (v w : V) :
    load ds (v,w) = load ds (w,v) := by
  change mass ds (across v w) = mass ds (across w v)
  rw [across_symm]

omit [DecidableEq V] in
theorem chain_sum (chain : Chain fs s x y ds) : load ds (x,y) = total Atom.price ds := by
  apply congr_total
  intro a m
  simp only [indicator,if_neg (chain a m).2,Rat.one_mul]

omit [DecidableEq V] in
theorem load_add (chain : Chain fs s x y ds) (no : ∀ D, Block fs s D → ¬order x y w v D) :
    load ds (x,v) + load ds (v,w) = load ds (x,w) := by
  unfold load
  rw [← add_sum]
  apply congr_total
  intro a m
  have notRev := no _ (chain a m).1
  have split := (chain a m).2
  by_cases i : a.cell x <;> by_cases j : a.cell y <;> by_cases k : a.cell v <;>
    by_cases l : a.cell w <;>
    simp [order,indicator,i,j,k,l,Rat.one_mul,Rat.zero_mul,Rat.add_zero,Rat.zero_add] at split notRev ⊢

theorem chain_dist (h : History I A lam fs s) (chain : Chain fs s x y ds) (v w : V) :
    load ds (v,w) = gap (load ds (x,v)) (load ds (x,w)) := by
  have nn := load_nn ds v w
  unfold gap
  rcases ordered h x y v w with p | p
  · have := load_add chain p; split <;> grind
  have eq := load_add chain p
  rw [load_symm ds w v] at eq
  split <;> grind

omit [DecidableEq V] in
theorem membership (p : ds.Perm levels) (c : Chain fs s x y ds) :
    Chain fs s x y levels := fun a m => c a (p.mem_iff.mpr m)

theorem ordered_shrink (h : History I A lam fs s) (chain : Chain fs s x y ds)
    (inc : Contracts F) (zero : F 0 = 0) :
    ∃ ls, Chain fs s x y ls ∧ Below ds ls ∧
      ∀ v w, load ls (v,w) = gap (F (load ds (x,v))) (F (load ds (x,w))) := by
  obtain ⟨es,p,ord⟩ := sort_chain h chain
  obtain ⟨ls,c,sub,k⟩ := shrink inc ord (membership p chain) 0
  refine ⟨ls,c,?_,?_⟩
  · intro g nn
    have u : mass ds g = mass es g := sum_perm _ p
    rw [u]; exact sub g nn
  have eq (v) : load ls (x,v) = F (load ds (x,v)) := by
    have u : load es (x,v) = load ds (x,v) := sum_perm _ p.symm
    rw [k,zero,Rat.zero_add,u]
    grind
  intro v w
  rw [chain_dist h c,eq,eq]

end

end Orienteering.Growth.Cuts
