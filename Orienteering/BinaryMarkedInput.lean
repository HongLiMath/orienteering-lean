import Orienteering.BinaryMarkedFixed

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

open Landmarks (settingFor)
def OnPorts (T : Tables V) (n k t : Nat) (orig v : V) (a : Fields.Numbers)
    (ports : List (Loops.Port V)) :=
  Prepared T n k t a orig (stateLabels T.vertices orig v ports)

theorem on_ports (z : Data k T I B) (f : Fields.Correct k I R cfg a₀) (orig v : V)
    (e : ports = (cfg.wholeBook I orig v R).ports) :
    OnPorts T I.vertices.length k cfg.k orig v a₀ ports := by
  subst ports
  apply prepared z f
  rw [z.labels_eq]
  exact past_size (fun _ => Evaluation.large_past cfg I orig v R) z.size orig v

def runFixed (T : Tables V) (n k m t i N : Nat) (orig v : V) (a : Fields.Numbers)
    (ports : List (Loops.Port V)) (ok : OnPorts T n k t orig v a ports) :=
  fixed T n k m t i N (ports.length+2) a orig (stateLabels T.vertices orig v ports) ok

theorem run_fixed (z : Data k T I B) (f : Fields.Correct k I R cfg a₀) (wp : 0 < cfg.width)
    (orig v : V) (e : ports = (cfg.wholeBook I orig v R).ports)
    (ok : OnPorts T I.vertices.length k cfg.k orig v a₀ ports) :
    let n := I.vertices.length
    let y := runFixed T n k (cfg.ticks n) cfg.k cfg.idx cfg.n orig v a₀ ports ok
    y.out = (cfg.draft I orig v R).extraWalks ∧
      y.work ≤ fixedCost cfg n k (cfg.portCount n+2) := by
  subst ports
  exact fixed_spec z f wp orig v (fun _ => Evaluation.large_past cfg I orig v R)
    (Nat.add_le_add_right (cfg.port_count I orig v R) 2) ok

structure Input (d e : Nat) (T : Tables V) (k n : Nat) (u v : V) (p : Fraction) : Prop where
  plain : Plain.Prepared d e T k n u v p
  marked :
    let a := Plain.run d e T k n u v p plain
    OnPorts T n (Fields.capacity d e n k) (settingFor d e 0).k u v a.out.1.1 a.out.1.2.2

theorem input_spec (d e : Nat) (z : Data k T I B) (a : Holds k p R) (u v : V) :
    Input d e T k I.vertices.length u v p := by
  have b := Plain.prepared d e z a u v
  obtain ⟨f,_,l,_,_⟩ := Plain.run_spec d e z a u v b
  exact ⟨b,on_ports (Mixing.widen z (Fields.capacity_le d e _ _)) f u v l⟩

end Marked

end Orienteering.Binary
