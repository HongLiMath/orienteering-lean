import Orienteering.Reversal

/-! Add the transport bounds over windows before using the available
discount. The flows may be any minimizing representatives. The lower
bound itself does not require their optimality. -/
namespace Orienteering.Transport
open DP
open Classical
noncomputable section
variable {V : Type} (I : Instance V)

structure WindowFlow (V : Type) where
  left : V
  right : V
  pairs : List (V × V)
  flow : List (Edge V)

structure Feasible (a : V) (R : Rat) (w : WindowFlow V) : Prop where
  sizes : ∀ z ∈ w.pairs, I.d z.1 z.2 ≤ R
  sep : Separated I a R w.pairs
  deviations : ∀ z ∈ w.pairs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2
  pos : ∀ e ∈ w.flow, 0 ≤ e.amount
  balance : Balance w.left w.right w.pairs w.flow

def distance (ws : List (WindowFlow V)) := total (fun w => volume I w.flow) ws
def projection (a : V) (ws : List (WindowFlow V)) :=
  total (fun w => I.d a w.right - I.d a w.left) ws
def reversed (ws : List (WindowFlow V)) := total (fun w => span I w.pairs) ws

theorem windows (a : V) (R : Rat) (ws : List (WindowFlow V))
    (valid : ∀ w ∈ ws, Feasible I a R w) :
    2 * projection I a ws + reversed I ws ≤ 2 * distance I ws := by
  unfold projection reversed distance
  induction ws with
  | nil => simp only [total]; grind
  | cons w ws ih =>
    obtain ⟨f,rest⟩ := List.forall_mem_cons.mp valid
    have lower := (reversal I a R f.sizes f.sep f.deviations f.pos f.balance).2
    specialize ih rest
    simp only [total]
    grind

/-- The first inequality of (target) concerns actual discounts and
the slack assigned to window edges. The second follows from reversal. -/
def Routing (gain saving α discount paths interior : Rat) : Prop :=
  ∃ a R ws, (∀ w ∈ ws, Feasible I a R w) ∧
    gain = projection I a ws ∧ 2 * saving ≤ reversed I ws ∧
    distance I ws - α ≤ 2 * discount - paths + 2 * interior

theorem Routing.bound {gain saving α discount paths interior : Rat}
    (r : Routing I gain saving α discount paths interior) :
    gain + saving - α ≤ 2 * discount - paths + 2 * interior := by
  obtain ⟨a,R,ws,valid,proj,save,pay⟩ := r
  have := windows I a R ws valid
  grind

end
end Orienteering.Transport
