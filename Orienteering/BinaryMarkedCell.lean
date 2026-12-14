import Orienteering.BinaryMarkedRunPoly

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
variable {a₀ : Fields.Numbers} {lab : DP.Labels V} {ports : List (Loops.Port V)}

def localInput (T : Tables V) (k : Nat) (a : Fields.Numbers) (orig : V)
    (lab : DP.Labels V) (i j : Nat) (v : V) :=
  Fields.localTable T k orig (lab.vertex i) v a.rad (lab.past i) (lab.past j)

def Prepared (T : Tables V) (n k t : Nat) (a : Fields.Numbers) (orig : V) (lab : DP.Labels V) :=
  ∀ i j v, Ready (localInput T k a orig lab i j v).out n k t (lab.vertex i) a

theorem local_numbers (a : Fields.Correct k I R cfg a₀) (orig u v : V) (xs ys : List V) :
    Fields.Correct k (Landmarks.localRewards I orig u v R xs ys) R cfg a₀ :=
  ⟨a.rad,a.lim,a.step,a.width,a.top,a.mesh,a.ordinary,a.ticks,a.pins⟩

theorem prepared (z : Data k T I B) (a : Fields.Correct k I R cfg a₀)
    (orig : V) (l : ∀ i, (lab.past i).length ≤ k) :
    Prepared T I.vertices.length k cfg.k a₀ orig lab := by
  intro i j v
  have y := (Fields.local_spec z a.rad orig (lab.vertex i) v (l i) (l j)).1
  exact ready y (local_numbers a _ _ _ _ _) _

def cell (T : Tables V) (n k m t i N b : Nat) (a : Fields.Numbers) (orig : V)
    (lab : DP.Labels V) (ok : Prepared T n k t a orig lab) (x y : Nat) (v : V) :=
  let u := localInput T k a orig lab x y v
  let z := execute u.out n k m i N t (lab.vertex x) v a (ok x y v)
  let out := z.out.map fun o => (⟨x,y,.walk v o⟩ : Loops.Proposal V)
  (⟨out,u.work+z.work+12*(z.out.length+1)+64*(b+k+1)⟩ : Eval _)

def cellCost (cfg : Landmarks.Config) (n k b : Nat) :=
  Fields.adjustCost k (Fields.availableCost k)+executeCost cfg n k+
    12*(cfg.walkCount n+1)+64*(b+k+1)

def proposals (cfg : Landmarks.Config) (I : Instance V) (R : Rat) (orig : V)
    (lab : DP.Labels V) (x y : Nat) (v : V) :=
  let J := Landmarks.localRewards I orig (lab.vertex x) v R (lab.past x) (lab.past y)
  (cfg.walks J (lab.vertex x) v).map fun o => (⟨x,y,.walk v o⟩ : Loops.Proposal V)

theorem cell_spec (z : Data k T I B) (a : Fields.Correct k I R cfg a₀)
    (orig : V) (l : ∀ i, (lab.past i).length ≤ k) (wp : 0 < cfg.width)
    (ok : Prepared T I.vertices.length k cfg.k a₀ orig lab) (le : t ≤ b) (x y : Nat) (v : V) :
    let n := I.vertices.length
    let zs := cell T n k (cfg.ticks n) cfg.k cfg.idx cfg.n t a₀ orig lab ok x y v
    let out := proposals cfg I R orig lab x y v
    zs.out = out ∧ zs.work ≤ cellCost cfg n k b ∧ out.length ≤ cfg.walkCount n := by
  obtain ⟨u,c⟩ := Fields.local_spec z a.rad orig (lab.vertex x) v (l x) (l y)
  obtain ⟨e,f,r⟩ := execute_spec u (local_numbers a _ _ _ _ _) wp (lab.vertex x) v (ok x y v)
  have cost := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c f)
    (Nat.mul_le_mul_left 12 (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq (congrArg List.length e)) r))))
    (Nat.mul_le_mul_left 64 (Nat.succ_le_succ (Nat.add_le_add_right le k)))
  refine ⟨congrArg (List.map (fun o => (⟨x,y,.walk v o⟩ : Loops.Proposal V))) e,cost,?_⟩
  rw [proposals,List.length_map]
  exact r

end Marked

end Orienteering.Binary
