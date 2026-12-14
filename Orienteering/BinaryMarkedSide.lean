import Orienteering.BinaryMarkTransitPoly

namespace Orienteering.Binary

namespace Marked
open Bits Growth Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Growth.Completion.Virtual
open Growth.Meter (Result)
open Evaluation (charged joinRows)
open Mixing (Sim PairReady)
open Flow (Charge)
open Forest (Journal)

variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {u v orig : V} {left right : List (Charge V)} {f f' : Landmark.Proposal V}
    {d : Landmarks.Task V} {plan : Completion.Plan V} {cfg : Landmarks.Config}
    {g : Landmarks.Guess V} {π : Fraction × Fraction} {θ : Rat × Rat}
    {α β : Journal V} {r s : Growth.Record V}

theorem lift_sim {X : Type} {v u : Result X} (r : Sim n i v u) (e : i ≤ w) :
    Sim n w v u := by
  intro h
  obtain ⟨p,t⟩ := r h
  exact ⟨p,Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.succ_le_succ e))⟩

theorem collect_sim {X Y : Type} {ls : List X} {v u : X → Result (List Y)}
    (r : ∀ f ∈ ls, Sim n w (v f) (u f)) :
    Sim n w (Evaluation.collect v ls) (Evaluation.collect u ls) := by
  induction ls with
  | nil => exact Sim.same n w ⟨[],1⟩
  | cons x xs ih =>
    intro l
    simp only [Evaluation.collect] at l
    obtain ⟨a,b⟩ := r x List.mem_cons_self (by omega)
    obtain ⟨e,t⟩ := ih (fun y m => r y (List.mem_cons_of_mem _ m)) (by omega)
    simp only [Evaluation.collect,a,e,true_and]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b (Mixing.unit_le ..)) (Mixing.unit_le ..)) t

theorem pos_collect {X Y : Type} (v : X → Result (List Y)) (ls : List X) :
    0 < (Evaluation.collect v ls).work := by
  cases ls <;> simp only [Evaluation.collect] <;> omega

structure Side (k c h : Nat) (I : Instance V) [DecidableEq V] (d : Landmarks.Task V)
    (x : Rat) (left : List (Charge V)) : Prop where
  lists : Evaluation.ListsAt I d h
  pos : 0 ≤ x
  small : 2*d.samples+3 ≤ k
  blocks : Paired (Flow.Matches k c) left (increments ((d.jobData I x).frames I))
  num : (increments ((d.jobData I x).frames I)).length ≤ Evaluation.frameRoom k

theorem Side.anchors (z : Side k c h I d x left) (e : f ∈ d.entries I x) :
    f.anchors.length ≤ k :=
  Nat.le_trans (z.lists.anchors_le e) z.small

theorem Side.units (z : Side k c h I d x left) (e : f ∈ d.entries I x) :
    Landmark.units f ≤ h := (z.lists.size z.pos).2 _ e

theorem charges (z : Data k T I B) (r : Forest.DescribesRun I c α (Meter.evaluate I d.activeSet x).out)
    (m : Evaluation.ListsAt I d h) (s : 2*d.samples+3 ≤ k) (e : 0 ≤ x) :
    let w := Flow.increments T k c α.periods
    Side k c h I d x w.out ∧ w.work ≤ Flow.incrementsCost k c := by
  obtain ⟨a,v,l⟩ := Flow.run_increments z r e
  rw [Meter.evaluate_eq] at a l
  exact ⟨⟨m,e,s,a,Nat.le_trans l (Flow.room_le z.size)⟩,v⟩

end Marked

end Orienteering.Binary
