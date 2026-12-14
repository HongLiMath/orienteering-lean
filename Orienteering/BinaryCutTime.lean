import Orienteering.BinaryMovementPoly

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

def cut (w : Nat) (p : Fraction) : List (Period V) → Eval (List (Period V))
  | [] => ⟨[],1⟩
  | f::fs =>
    let e := atMost (w+1) f.move.1 p
    if e.out then
      let v := rsub (w+1) p f.move.1
      let d := cut w v.out fs
      ⟨f::d.out,e.work+v.work+d.work+8⟩
    else ⟨[],e.work+4⟩

def cutCost (w n : Nat) := n*(lessCost (w+1)+addCost (w+1)+12)+1

/-- The weak inequality includes the full run of simultaneous
zero-duration events at the chosen time. -/
theorem cut_spec (r : Paired (AtPeriod I c) fs gs) (v : Holds b p x)
    (l : b+(c+1)*gs.length ≤ w) :
    Paired (AtPeriod I c) (cut w p fs).out (Evaluation.timed x gs).out ∧
    (cut w p fs).work ≤ cutCost w gs.length := by
  induction r generalizing b x p with
  | nil => exact ⟨.nil,by simp [cut,cutCost]⟩
  | @cons u y fs gs d _ ih =>
    rw [List.length_cons,Nat.mul_succ] at l
    have t := d.move.amount
    have cmp := (t.mono (by omega : c ≤ w)).le (v.mono (by omega))
    simp only [cut,Evaluation.timed,cmp,List.length_cons,cutCost,Nat.succ_mul gs.length]
    split
    · obtain ⟨a,z⟩ := ih (v.sub t (by omega : b+c+1 ≤ w)) (by omega)
      have e := rsub_work (w+1) p u.move.1
      unfold cutCost at z
      exact ⟨.cons d a,by simp only [atMost,less_work];omega⟩
    · exact ⟨.nil,by simp only [atMost,less_work];omega⟩
end Mixing

end Orienteering.Binary
