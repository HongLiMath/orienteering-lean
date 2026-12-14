import Orienteering.BitsZone

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

open Growth.Param Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable [DecidableEq V] {tree : Wood V}
variable {A : V → Bool} {lam L : Rat} {Z : Zone V}

/-- Numerical operands used in an iteration of process. The bound
on every sublist also covers the successive return values of cap. -/
structure PivotData (B : Nat) (I : Instance V) (g : V × V → Rat) (bs : List (Block V))
    (z : Discount.State V (Key V)) : Prop where
  arc : ∀ e ∈ z.es, Size B (z.w e)
  mass : ∀ q, Size B (Discount.mass Prod.fst z.es z.w q)
  rate : ∀ d, direction (wiring I z.top Prod.fst) z.es z.w = some d →
    Size B (Discount.rate Prod.fst (fun e : Key V => residual g bs e.1) z.es z.bs z.w d)
  ratios : ∀ d, direction (wiring I z.top Prod.fst) z.es z.w = some d →
    let v := signed Prod.fst (fun e : Key V => residual g bs e.1) z.es z.bs z.w d
    let ls := limits Prod.fst z.es z.bs z.w v
    (∀ r ∈ ls, Size B r.room ∧ Size B r.rate) ∧
      (∀ vs : List Limit, vs ⊆ ls → Size B (Limit.step vs))

def pivotBits (R b c : Nat) := rateBits R b + (c+R+2+(R*R+R))

theorem RoundingBounds.pivot {z : Discount.State V (Key V)}
    (h : RoundingBounds n b c z) (I : Instance V) (sz : bs.length ≤ m)
    (w : ∀ r ∈ bs, Size b r.weight) (cost : ∀ e, Size b (g e)) :
    PivotData (pivotBits n (b+residualBits m b) c) I g bs z := by
  refine ⟨fun e mem => (h.keys.arc e mem).mono (by unfold pivotBits; omega),
    fun q => (h.keys.mass Prod.fst q).mono (by unfold pivotBits; omega),?_,?_⟩
  · intro d dir
    exact (h.rate I Prod.fst (j := residualBits m b)
      (f := fun e : Key V => residual g bs e.1) (fun e => residual_size cost w sz e.1) dir).mono
      (Nat.le_add_right ..)
  · intro d dir v ls
    have sg : ∀ e, Scale 1 (n*n) (v e) :=
      signed_bound dir h.keys.size Prod.fst (fun e : Key V => residual g bs e.1) z.bs
    obtain ⟨a,t⟩ := limit_operands h.keys Prod.fst z.bs sg
    refine ⟨?_,fun vs sub => (t vs sub).mono (Nat.le_add_left ..)⟩
    intro r mem
    exact ⟨(a r mem).1.mono (by unfold pivotBits; omega),
      (a r mem).2.mono (by unfold pivotBits; omega)⟩

end Orienteering.Bits
