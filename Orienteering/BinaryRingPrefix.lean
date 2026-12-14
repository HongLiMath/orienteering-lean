import Orienteering.BinaryRingDistance

namespace Orienteering.Binary

namespace Reserves
open Bits Growth Growth.Param
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Forest (Journal DescribesRun)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η : Rat} {p q : Fraction}
    {f : Journal V} {a : Growth.Record V} {A base : V → Bool}
    {cfg : Scheme V} {plan : Completion.Plan V}
    {es : List (V × V)} {xs : List V} {tree : Wood V} {s : Discount.Block V}
    {θ : Rat × Rat}

def stop (T : Tables V) (k w : Nat) (x : V) (q : Fraction) : List (V × V) → Eval (Trip V)
  | [] => ⟨⟨x,x,[]⟩,1⟩
  | e :: es =>
    let r := reaches T k w q e.1 e.2
    if r.out.1 then ⟨⟨x,e.2,[e]⟩,r.work+8⟩ else
    let v := rsub (w+1) q r.out.2
    let u := stop T k w e.2 v.out es
    ⟨⟨x,u.out.dst,e :: u.out.arcs⟩,r.work+v.work+u.work+12⟩

def stopCost (k w n : Nat) := n*(reachesCost k w+(addCost (w+1)+2)+12)+1

theorem stop_spec (u : Data k T I B) (z : Holds b q g)
    (len : b + (k+1)*es.length ≤ w) (x : V) :
    (stop T k w x q es).out = Discount.Reserve.stopAt I x g es ∧
    (stop T k w x q es).work ≤ stopCost k w es.length := by
  induction es generalizing x b q g with
  | nil => exact ⟨rfl,by simp [stop,stopCost]⟩
  | cons e es ih =>
    simp only [List.length_cons,Nat.mul_succ] at len
    obtain ⟨a,d,t⟩ := reaches_spec u (z.mono (show b ≤ w by omega)) (by omega) e.1 e.2
    have v := z.sub d (show b+k+1 ≤ w by omega)
    have h := rsub_work (w+1) q (reaches T k w q e.1 e.2).out.2
    obtain ⟨eq,r⟩ := ih v (by omega) e.2
    simp only [stop,Discount.Reserve.stopAt,Discount.metric,a]
    simp only [stopCost,List.length_cons,Nat.succ_mul] at r ⊢
    split
    · exact ⟨rfl,by simp only; omega⟩
    · rw [eq]
      exact ⟨rfl,by simp only; omega⟩

end Reserves

end Orienteering.Binary
