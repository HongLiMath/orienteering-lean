import Orienteering.BinaryQueryPricePair

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}

theorem paired_collect {X Y U : Type} {P : X → Y → Prop}
    {xs : List X} {ys : List Y} {f : X → Eval (List U)} {g : Y → Meter.Result (List U)}
    (a : Paired P xs ys) (l : ys.length ≤ n)
    (h : ∀ x y, y ∈ ys → P x y →
      (f x).out = (g y).out ∧ (f x).work ≤ m ∧ (g y).out.length ≤ k) :
    (many f xs).out = (Evaluation.collect g ys).out ∧
      (many f xs).work ≤ manyCost n m k := by
  rw [Evaluation.collect_out]
  have aux : (many f xs).out = (ys.flatMap fun y => (g y).out) ∧
      (many f xs).work ≤ manyCost ys.length m k := by
    clear l
    induction a with
    | nil => exact ⟨rfl,by simp [many,manyCost]⟩
    | @cons x y xs ys d _ ih =>
      obtain ⟨p,w,u⟩ := h x y List.mem_cons_self d
      obtain ⟨q,v⟩ := ih (fun a b t => h a b (List.mem_cons_of_mem _ t))
      simp only [many,p,q,List.flatMap_cons,List.length_cons,manyCost,Nat.succ_mul ys.length]
      unfold manyCost at v
      exact ⟨trivial,by omega⟩
  exact ⟨aux.1,Nat.le_trans aux.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)⟩

end Queries

end Orienteering.Binary
