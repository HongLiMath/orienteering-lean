import Orienteering.BinaryPenalty

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}

def edgeCost (T : Tables V) (k b : Nat) (R : ZoneTable V) (p : Fraction) (e : V × V) :=
  let d := lookup k e T.dist
  let v := if allowed R e then zero else p
  let z := radd (k+b+1+1) d.out v
  (⟨z.out,d.work+z.work+8*(k+1)*(k+1)+8⟩ : Eval _)

def edgeWork (k b : Nat) := readCost k+addCost (k+b+1+1)+8*(k+1)*(k+1)+8

theorem edge_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds b p x) (e : V × V) :
    Holds (k+b+1) (edgeCost T k b R p e).out (Zone.charged I Z x e) ∧
    (edgeCost T k b R p e).work ≤ edgeWork k b := by
  have g : Holds b (if allowed R e then zero else p) (if Z.inside e then 0 else x) := by
    rw [a.allowed_eq]
    split
    · exact Holds.zero _
    · exact u
  simp only [edgeCost,Zone.charged,Discount.metric,edgeWork]
  exact ⟨(h.dist_holds e.1 e.2).add g (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (h.dist_work e.1 e.2) (radd_work ..)) _) _⟩

structure Fees (V : Type) where
  costs : List ((V × V) × Fraction)

structure Costs (k b : Nat) (F : Fees V) (g : V × V → Rat) : Prop where
  len : F.costs.length ≤ k*k
  holds : ∀ e, Holds b (lookup k e F.costs).out (g e)

variable {F : Fees V} {cost : V × V → Rat}

theorem Costs.get (d : Costs k b F cost) (e : V × V) :
    (lookup k e F.costs).work ≤ readCost k :=
  Nat.le_trans (lookup_work ..) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_trans d.len (Nat.le_add_right ..))) _)

def fees (T : Tables V) (k b : Nat) (R : ZoneTable V) (p : Fraction) :=
  let a := visit (keyed (edgeCost T k b R p)) (pairs T.vertices)
  (⟨Fees.mk a.out,a.work+12*(k*k+1)⟩ : Eval _)

def feesCost (k b : Nat) := visitCost (k*k) (edgeWork k b+2)+12*(k*k+1)

theorem fees_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds b p x) :
    let z := fees T k b R p
    Costs k (k+b+1) z.out (Zone.charged I Z x) ∧ z.work ≤ feesCost k b := by
  have l : (pairs I.vertices).length ≤ k*k :=
    Nat.le_trans (Nat.le_of_eq (pair_count ..)) (Nat.mul_le_mul h.size h.size)
  have c (e : V × V) (_ : e ∈ pairs I.vertices) :
      (keyed (edgeCost T k b R p) e).work ≤ edgeWork k b+2 :=
    Nat.add_le_add_right (edge_spec h a u e).2 2
  simp only [fees,h.vertices]
  refine ⟨⟨?_,?_⟩,Nat.add_le_add_right (visit_work c l) _⟩
  · simp only [visit_out,List.length_map]; exact l
  · intro e
    have m : e ∈ pairs I.vertices := List.mem_flatMap.mpr
      ⟨e.1,I.complete _,List.mem_map.mpr ⟨e.2,I.complete _,rfl⟩⟩
    simp only [visit_out,keyed,lookup_map _ _ m]
    exact (edge_spec h a u e).1

end Flow

end Orienteering.Binary
