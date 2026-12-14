import Orienteering.BinaryWindowAll

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}
variable {ps : List (Part V)} {dev : V → Rat} {gap : V × V → Gap.Slot V} {offset : Rat}
    {jobs₀ : List (Group V)} {d₀ : Layout V} {sched : Movement.Schedule V}
    {plan : Carve.Plan V}
open Growth.Completion.Restricted.Series.Loops
open Evaluation (Request prepareItem)
variable {s₀ : Settings V} {L : DP.Labels V} {α ω : Nat} {req : Request V}
variable {gs : List (Guess V)} {ports : List (Growth.Completion.Restricted.Series.Loops.Port V)} {us : List (Queries.Packet V)}
    {rs : List (Request V)} {r₀ : V} {ρ : Rat}

/-- This proof field is needed to run the verified forest routine. It
depends only on correctness of the packets and does not change them. -/
def Sound (w : Nat) (us : List (Queries.Packet V)) :=
  ∀ u ∈ us, ∃ I B, Data w u.input.table I B

theorem sound (p : Paired (Queries.Valid w) us rs) : Sound w us := by
  induction p with
  | nil => intro v h; contradiction
  | cons e _ ih => exact List.forall_mem_cons.mpr ⟨e.data,ih⟩

def check (w : Nat) : (us : List (Queries.Packet V)) → Sound w us → List (Queries.Checked w V)
  | [],_ => []
  | u::us,h => ⟨u,h u List.mem_cons_self⟩ :: check w us (fun v e=>h v (List.mem_cons_of_mem _ e))

theorem checked (p : Paired (Queries.Valid w) us rs) (h : Sound w us) :
    Paired Queries.DescribesRequest (check w us h) rs := by
  induction p with
  | nil => exact .nil
  | cons e _ ih =>
    rw [check]
    exact .cons e (ih _)

end Windows

end Orienteering.Binary
