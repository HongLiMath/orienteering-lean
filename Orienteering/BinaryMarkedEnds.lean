import Orienteering.BinaryMarkedSide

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

def path (T : Tables V) (k c l h : Nat) (left : List (Charge V)) (p : Fraction)
    (f : Landmark.Proposal V) :=
  let r := Marks.clip T k c (Evaluation.frameRoom k) l h left p f false
  (⟨arcs r.out,r.work+12*(4*h+1)⟩ : Eval _)

def pathCost (k c l h : Nat) :=
  Marks.clipCost k c (Evaluation.frameRoom k) l h+12*(4*h+1)

theorem path_spec (z : Data k T I B) (a : Side k c h I d x left) (s : Holds l p d.goal)
    (mem : f ∈ d.entries I x) :
    let r := path T k c l h left p f
    r.out = (Evaluation.entryRoute I d x h f).out ∧ r.work ≤ pathCost k c l h ∧
    0 < (Evaluation.entryRoute I d x h f).work ∧ r.out.length ≤ 4*h := by
  obtain ⟨e,w,r⟩ := Marks.short_spec (d:=d.jobData I x) z s a.blocks a.num
    (a.anchors mem) (a.units mem)
  simp only [path,Evaluation.entry_route_eq,e]
  refine ⟨rfl,Nat.add_le_add_right w _,?_,Nat.le_trans (Nat.le_add_left ..) r⟩
  simp only [Evaluation.entryRoute]
  omega

def ends (T : Tables V) (k c l h n j : Nat) (I : Instance V) (plan : Completion.Plan V)
    (r : Growth.Record V) (left : List (Charge V)) (p : Fraction)
    (fs : List (Landmark.Proposal V)) :=
  Evaluation.collect (fun f =>
    let y := path T k c l h left p f
    charged y.work (Mixing.ordinary T k n I (reroute plan y.out) r j)) fs

theorem ends_sim (z : Data k T I B) (a : Side k c h I d x left) (s : Holds l p d.goal)
    (m : Mixing.Ready T I k n j i) (e : d.plan.n ≤ n)
    (b : i ≤ w) (g : pathCost k c l h ≤ w) :
    Sim n w (ends T k c l h n j I d.plan (Meter.evaluate I d.activeSet x).out left p (d.entries I x))
      (Evaluation.entryEnds I d x h j (d.entries I x)) := by
  unfold ends Evaluation.entryEnds
  apply collect_sim
  intro f mem
  obtain ⟨p₀,v,lo,_⟩ := path_spec z a s mem
  dsimp only
  rw [p₀]
  have c₀ := m.ordinary_sim (plan:=reroute d.plan (Evaluation.entryRoute I d x h f).out) e d.activeSet x
  have g₀ := Mixing.small_le (Nat.le_trans v g) lo
  exact Sim.pre (lift_sim c₀ b) g₀

end Marked

end Orienteering.Binary
