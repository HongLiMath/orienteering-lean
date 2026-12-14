import Orienteering.LandmarkAll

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

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}


def Narrow (I : Instance V) (Z : Zone V) (D : Rat) :=
  ∀ x y, Z.allowed x → Z.allowed y → I.d x y ≤ D

omit [DecidableEq V] in
theorem narrow_length (h : Narrow I Z D) (legal : Z.Legal es) :
    total (metric I) es ≤ (es.length:Rat)*D := by
  induction es with
  | nil => change 0 ≤ (0:Rat)*D; grind
  | cons e es ih =>
    have k := Bool.and_eq_true_iff.mp (legal e (.head _))
    have hi : metric I e ≤ D := h _ _ k.1 k.2
    have rest := ih (fun _ m => legal _ (.tail _ m))
    rw [total,List.length_cons,Rat.natCast_add]; grind

omit [DecidableEq V] in
theorem rings_legal (g : Rings Z pins ts) : Z.Legal (arcs ts) := by
  induction ts with
  | nil => simp [arcs,Zone.Legal]
  | cons q ts ih =>
    exact legal_join (g q (.head _)).2.2.2.2 (ih (fun _ m => g _ (.tail _ m)))

/-- Stop on the first edge reaching B. In the final short piece
the algorithm never asks to split. -/
def slice (I : Instance V) (B : Rat) (x : V) : Pairs V → V × Pairs V × Pairs V
  | [] => (x,[],[])
  | e::es =>
    if B ≤ metric I e then (e.2,[e],es) else
      let r := slice I (B-metric I e) e.2 es
      (r.1,e::r.2.1,r.2.2)

structure Sliced (I : Instance V) (Z : Zone V) (D B : Rat) (x y : V) (es : Pairs V)
    (r : V × Pairs V × Pairs V) : Prop where
  left : Trail x r.1 r.2.1
  right : Trail r.1 y r.2.2
  allowed : Z.allowed r.1
  all : r.2.1 ++ r.2.2 = es
  lo : B ≤ total (metric I) r.2.1
  hi : total (metric I) r.2.1 ≤ B+D

omit [DecidableEq V] in
theorem sliced (h : Narrow I Z D) (tr : Trail x y es) (legal : Z.Legal es)
    (pos : 0 < B) (le : B ≤ total (metric I) es) :
    Sliced I Z D B x y es (slice I B x es) := by
  induction tr generalizing B with
  | nil => exact False.elim (Rat.not_le.mpr pos le)
  | @cons a b c es tr ih =>
    have near := Bool.and_eq_true_iff.mp (legal (b,a) (.head _))
    have hi : metric I (b,a) ≤ D := h b a near.1 near.2
    rw [total] at le
    rw [slice]
    split
    · next yes =>
      refine ⟨.cons (.nil _),tr,near.2,rfl,?_,?_⟩ <;> dsimp only [total] <;> grind
    next no =>
      have t := ih (fun _ m => legal _ (.tail _ m))
        (B := B - metric I (b,a)) (by grind) (by grind)
      refine ⟨.cons t.left,t.right,t.allowed,congrArg (List.cons (b,a)) t.all,?_,?_⟩
      · have := t.lo; dsimp only [total]; grind
      have := t.hi; dsimp only [total]; grind

end Orienteering.Discount.Landmark
