import Orienteering.LeafStages
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

open Completion Poly Discount.Carve.Band.Boundary
variable {fs : List (Frame V)} {s : State V} {H H' : Pairs V}

/-- Each growth block is a mask represented by two representative
queries and an equality test. The parameter j charges the mask call. -/
def masks (j : Nat) (H : Pairs V) (fs : List (Frame V)) :=
  selectAll (fun p => ⟨!(H.any fun e => p e.1 || p e.2),spanWork H.length (2*j+4)⟩)
    (Growth.candidates fs)

theorem masks_eq (j : Nat) (H : Pairs V) (fs : List (Frame V)) :
    (masks j H fs).out = rules H fs := by rw [masks,select_out]; rfl

def maskWork (n j : Nat) := spanWork n (two n j)

theorem masks_le (hf : fs.length ≤ n) (hh : H.length ≤ n) (j : Nat) :
    (masks j H fs).work ≤ maskWork n j :=
  select_work (Nat.le_trans (List.length_filterMap_le ..) hf) (fun _ => two_le hh j)

def setupWork (b u : Nat) := 18*(b+1)*(u+1)+8

/-- Produce the sequence on the old forest. The promoted set is
computed with the new rules, the deletions use the old rules. -/
def promoteRun (j : Nat) (I : Instance V) (H H' : Pairs V)
    (fs : List (Frame V)) (s : State V) : Result (List (List V × V)) :=
  let w := complete I H fs
  let bs := blockList I fs s
  let before := masks j H fs
  let after := masks j H' fs
  let p := evaluate j I w.out bs after.out I.vertices I.vertices.length
  let t := evaluate j I w.out bs before.out p.out.1 p.out.1.length
  let z := stages p.out.1 t.out.2
  ⟨z.out,w.work + setupWork fs.length I.vertices.length + before.work +
    after.work + p.work + t.work + z.work⟩

theorem promote_eq (j : Nat) (I : Instance V) (b : Completion.Plan V) (H' : Pairs V)
    (fs : List (Frame V)) (s : State V) :
    (promoteRun j I b.H H' fs s).out = upViews I b fs s H' := by
  simp only [promoteRun,stages_eq,evaluate_eq,masks_eq,complete_eq]
  rfl

def promoteLimit (n j : Nat) := completeCost n + setupWork n n + maskWork n j +
  maskWork n j + limit n j + limit n j + (n*(spanWork n 2+6)+1)

theorem promote_le (h : Fits I H H' fs n) (j : Nat) (s : State V) :
    (promoteRun j I H H' fs s).work ≤ promoteLimit n j := by
  have le : H.length ≤ n := Nat.le_trans (Nat.le_add_right ..) h.first
  let w := (complete I H fs).out
  let bs := blockList I fs s
  let vs := (evaluate j I w bs (rules H' fs) I.vertices I.vertices.length).out.1
  obtain ⟨_,size,_,cost⟩ := evaluate_spec (h.sizes H' s) h.vertices j
  obtain ⟨_,_,size',cost'⟩ := evaluate_spec (h.sizes H s) size j
  have initial : setupWork fs.length I.vertices.length ≤ setupWork n n :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.frames _))
      (Nat.add_le_add_right h.vertices _)) _
  simp only [promoteRun,masks_eq]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (complete_le h.vertices h.frames le) initial)
    (masks_le h.frames le j)) (masks_le h.frames h.second j)) cost) cost') ?_
  exact Nat.le_trans (stages_le size _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ size') _)

theorem promote_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => promoteLimit (f n) (g n)) := by
  have one := p.plus (constant 1)
  have init := (((constant 18).times one).times one).plus (constant 8)
  have mask := span_poly p (span_poly p (((constant 2).times q).plus (constant 4)))
  have l := limit_poly p q
  have tail := (p.times ((span_poly p (constant 2)).plus (constant 6))).plus (constant 1)
  exact ((((((complete_poly p).plus init).plus mask).plus mask).plus l).plus l).plus tail

end Orienteering.Growth.Param.Wood.Measure
