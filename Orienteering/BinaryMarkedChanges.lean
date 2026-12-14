import Orienteering.BinaryMarkedReturns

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

def changes (T : Tables V) (k c l h : Nat) (left right : List (Charge V)) (p a : Fraction)
    (xs ys : List (Landmark.Proposal V)) :=
  Evaluation.collect (fun f => Evaluation.collect
    (Marks.transit T k c (Evaluation.frameRoom k) l h left right p a f) ys) xs

def stepCost (k c l h : Nat) := Marks.transitCost k c (Evaluation.frameRoom k) l h

theorem changes_sim (z : Data k T I B) (e : Side k c h I d x left) (v : Side k c h I d y right)
    (s : Holds l p d.goal) (t : Holds l a d.diam) (g : stepCost k c l h ≤ w) :
    Sim n w (changes T k c l h left right p a (d.entries I x) (d.entries I y))
      (Evaluation.allTransits I d x y h (d.entries I x) (d.entries I y)) := by
  unfold changes Evaluation.allTransits
  apply collect_sim
  intro f mem
  apply collect_sim
  intro f' mem' _
  obtain ⟨o,u⟩ := Marks.transit_spec (lam:=y) (d:=d.jobData I x) z s t e.blocks v.blocks
    e.num v.num (e.anchors mem) (e.units mem) (v.anchors mem') (v.units mem')
  refine ⟨o.trans (Evaluation.run_transit_eq I (d.jobData I x) y d.diam d.goal h
    (2*d.samples+3) f f').symm,Mixing.small_le (Nat.le_trans u.work g) ?_⟩
  simp only [Evaluation.runTransit,charged]
  omega

def offer (T : Tables V) (k c l h n j : Nat) (I : Instance V) (plan : Completion.Plan V)
    (r : Growth.Record V) (left right : List (Charge V)) (p a : Fraction)
    (xs ys : List (Landmark.Proposal V)) :=
  let z := changes T k c l h left right p a xs ys
  charged z.work (Mixing.changeRows T k n I plan r j z.out)

theorem offer_sim (z : Data k T I B) (e : Side k c h I d x left) (v : Side k c h I d y right)
    (s : Holds l p d.goal) (t : Holds l a d.diam) (g : stepCost k c l h ≤ w)
    (u : Mixing.Ready T I k n j i) (m : d.plan.n ≤ n) (b : i ≤ w) (r : Growth.Record V) :
    Sim n w (offer T k c l h n j I d.plan r left right p a (d.entries I x) (d.entries I y))
      (Evaluation.offerTransits I d x y h j r (d.entries I x) (d.entries I y)) := by
  intro bound
  have l₀ := bound
  simp only [Evaluation.offerTransits,charged] at l₀
  obtain ⟨eq,c₀⟩ := changes_sim (n:=n) z e v s t g (by omega)
  dsimp only [offer]
  rw [eq]
  have y₀ := u.change_rows (plan:=d.plan) m r (Evaluation.allTransits I d x y h (d.entries I x) (d.entries I y)).out
  exact Sim.pre (lift_sim y₀ b) c₀ bound

end Marked

end Orienteering.Binary
