import Orienteering.BinaryTwoFlows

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
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {π : Fraction × Fraction} {θ : Rat × Rat}
    {entries : List (Evaluation.Request V)} {js : List Forest.InputJob}
    {η : Rat}

theorem visit_mem {X Y U : Type} {xs : List X} {ys : List Y}
    {P : X → Y → Prop} {Q : U → Y → Prop} {f : X → Eval U}
    (a : Paired P xs ys) (l : ys.length ≤ n)
    (d : ∀ x y, y ∈ ys → P x y → Q (f x).out y ∧ (f x).work ≤ m) :
    Paired Q (visit f xs).out ys ∧ (visit f xs).work ≤ visitCost n m := by
  induction a generalizing n with
  | nil => exact ⟨.nil,by simp [visit,visitCost]⟩
  | @cons x y xs ys v _ ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨u,w⟩ := d x y List.mem_cons_self v
      obtain ⟨r,c⟩ := ih (Nat.le_of_succ_le_succ l)
        (fun z e mem => d z e (List.mem_cons_of_mem _ mem))
      refine ⟨.cons u r,?_⟩
      simp only [visit,visitCost,Nat.succ_mul n] at c ⊢
      omega

def onGrid (js : List Forest.InputJob) (T : Tables V) (k m l n j : Nat)
    (flags : List V) (R : ZoneTable V) (p q : Fraction) (qs : List (V × V)) :=
  let a := Forest.pricePairs k js p q m
  let d := visit (startBoth T k (Forest.gridWidth k) k l n j flags R p qs) a.out
  (⟨d.out,a.work+d.work+6⟩ : Eval _)

def onGridCost (k N l n j : Nat) :=
  Forest.pairsCost k+visitCost (Param.gridCount k)
    (twoCost k (Forest.gridWidth k) k N l n j)+6

theorem on_grid (jobs : Forest.HasJobs k js (entries.map fun u => u.asQuery.task))
    (v : Holds k p L) (s : Holds k q η) (ticks : m ≤ k) (cnt : entries.length ≤ k)
    (h : Data k T I B) (a : RegionData k R Z) (f : Flags k flags A)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j i : Nat) :
    let z := onGrid js T k m l n j flags R p q qs
    Paired (Both k (Forest.gridWidth k) k l n j i I A Z L qs) z.out
      (Evaluation.pricePairs entries L η m).out ∧
    z.work ≤ onGridCost k I.vertices.length l n j := by
  obtain ⟨d,c,len⟩ := jobs.request_pairs v s ticks cnt
  have spec := visit_mem
    (f := startBoth T k (Forest.gridWidth k) k l n j flags R p qs)
    (Q := Both k (Forest.gridWidth k) k l n j i I A Z L qs)
    d len (fun _ _ mem x => two_spec h a v f x (pair_sign mem).1 (pair_sign mem).2 e sz j i)
  exact ⟨spec.1,Nat.add_le_add_right (Nat.add_le_add c spec.2) _⟩

end Flow

end Orienteering.Binary
