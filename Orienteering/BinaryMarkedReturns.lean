import Orienteering.BinaryMarkedEnds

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

def returns (T : Tables V) (k c l h n j m b : Nat) (I : Instance V)
    (plan : Completion.Plan V) (α β : Journal V) (r s : Growth.Record V)
    (right : List (Charge V)) (p q : Fraction) (fs : List (Landmark.Proposal V)) :=
  Evaluation.collect (fun f =>
    let y := path T k c l h right p f
    charged y.work (Mixing.returnRows T k n c m b I (reroute plan y.out) α β r s j q)) fs

theorem returns_sim (z : Data k T I B) (a : Side k c h I d y right) (v : Holds l p d.goal)
    (u : PairReady T I k n j i c m b α β r s q η)
    (e : d.plan.n ≤ n) (t : 4*h ≤ n) (b₀ : i ≤ w) (g : pathCost k c l h ≤ w) :
    Sim n w (returns T k c l h n j m b I d.plan α β r s right p q (d.entries I y))
      (Evaluation.entryReturns I d y η h j m r s (d.entries I y)) := by
  unfold returns Evaluation.entryReturns
  apply collect_sim
  intro f mem
  obtain ⟨p₀,c₀,lo,l₀⟩ := path_spec z a v mem
  dsimp only
  rw [p₀] at l₀ ⊢
  have d₀ := u.return_rows (plan:=reroute d.plan (Evaluation.entryRoute I d y h f).out)
    e (Nat.le_trans l₀ t)
  have g₀ := Mixing.small_le (Nat.le_trans c₀ g) lo
  exact Sim.pre (lift_sim d₀ b₀) g₀

end Marked

end Orienteering.Binary
