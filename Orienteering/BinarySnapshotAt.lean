import Orienteering.BinaryMixTime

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

def snapshot (T : Tables V) (k c m j n h : Nat) (es : List (V × V)) (f g : Journal V)
    (q : Fraction) (i : Nat) :=
  let u := atTime c m j n q i f.periods
  let z := complete T k (n+n) h es (u.out++g.periods)
  (⟨z.out,u.work+z.work+6*(n+1)⟩ : Eval _)

def snapshotCost (k c m j n h : Nat) := timeCost c m j n+completeCost k (n+n) h+6*(n+1)

theorem snapshot_spec (u : Data k T I B) (r : DescribesRun I c f a)
    (s : DescribesRun I c g d) (left : a.periods.length ≤ n) (right : d.periods.length ≤ n)
    (sz : plan.H.length ≤ h) (v : Holds j q η) (l : i ≤ m) :
    let z := snapshot T k c m j n h plan.H f g q i
    z.out = (Evaluation.snapshot I plan a d η i).out ∧ z.work ≤ snapshotCost k c m j n h := by
  obtain ⟨w,t⟩ := at_time r.periods left v l
  have len := Nat.le_trans (Evaluation.timed_le a.periods ((i:Rat)*η)).1 left
  obtain ⟨e,p⟩ := complete_spec u (w.append s.periods)
    (n:=n+n) (by rw [List.length_append];exact Nat.add_le_add len right) sz
  simp only [snapshot,Evaluation.snapshot,Wood.Measure.complete_eq,e]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add t p) _⟩
end Mixing

end Orienteering.Binary
