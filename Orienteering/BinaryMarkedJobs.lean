import Orienteering.BinaryMarkedItems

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
open Param
variable {zs : List (Fraction × Fraction)} {js : List Forest.InputJob} {ps : List Param.Job}
variable {z₀ : Packet V} {us : List (Packet V)} {gs : List (Landmarks.Guess V)}

def Sound (k : Nat) (us : List (Packet V)) := ∀ u ∈ us, ∃ I B, Data k u.table I B

theorem sound (d : Paired (Valid k I cfg u) us gs) : Sound k us := by
  induction d with
  | nil => intro v h; contradiction
  | cons e _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,0,e.data⟩,ih⟩

structure Checked (k : Nat) (V : Type) [DecidableEq V] where
  packet : Packet V
  ok : ∃ I B, Data k packet.table I B

def check (k : Nat) : (us : List (Packet V)) → Sound k us → List (Checked k V)
  | [],_ => []
  | u::us,h => ⟨u,h u List.mem_cons_self⟩ :: check k us (fun v e=>h v (List.mem_cons_of_mem _ e))

def Describes (I : Instance V) (cfg : Landmarks.Config) (u : V) (z : Checked k V)
    (g : Landmarks.Guess V) := Valid k I cfg u z.packet g

theorem checked (d : Paired (Valid k I cfg u) us gs) (e : Sound k us) :
    Paired (Describes I cfg u) (check k us e) gs := by
  induction d with
  | nil => exact .nil
  | cons a _ ih =>
    rw [check]
    exact .cons a (ih _)

def job (u v : V) (z : Checked k V) :=
  Forest.pack z.packet.table (Fields.pins u v z.packet.guess)

theorem jobs {cs : List (Checked k V)} (d : Paired (Describes I cfg u) cs gs)
    (l : 2*cfg.k+5 ≤ k) (v : V) :
    Forest.HasJobs k (cs.map (job u v)) (gs.map fun g => g.priceJob cfg I u v) := by
  induction d with
  | nil => exact .nil
  | cons a _ ih =>
    unfold Describes at a
    rw [List.map_cons,List.map_cons,job,a.guess]
    exact .cons (.make a.data (Fields.pin_spec (cfg:=cfg) a.len l u v)) ih

end Marked

end Orienteering.Binary
