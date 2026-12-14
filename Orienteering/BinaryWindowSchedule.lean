import Orienteering.BinaryWindowGroups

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

def schedule (par : Parameters) (T : Tables V) (k : Nat) (p : Fraction) (zs : List V) :
    List (Part V) → Eval (Movement.Schedule V)
  | [] => ⟨.stop,1⟩
  | .gap _ :: ps =>
    let y := schedule par T k p zs ps
    ⟨.gap y.out,y.work+8⟩
  | .win _ plan _ :: ps =>
    let js := groups par T k p zs plan
    let y := schedule par T k p zs ps
    ⟨.win js.out plan.links y.out,y.work+(js.work+8)⟩

def schedCost (par : Parameters) (k : Nat) := 1+par.M*(groupsCost par k+8)

theorem schedule_spec (d : Data k T I B) (v : Holds k p g) (h : zs.length ≤ par.M)
    (e : ∀ t ∈ ps, Short par.M t) (gap : V × V → Gap.Slot V) (y : V)
    (dev : V → Rat) (offset : Rat) :
    (schedule par T k p zs ps).out = Queries.encodeLayout I.vertices
      (layout I g par.D par.H zs gap y dev offset ps) ∧
    (schedule par T k p zs ps).work ≤ 1+ps.length*(groupsCost par k+8) := by
  induction ps with
  | nil => exact ⟨rfl,Nat.le_add_right ..⟩
  | cons part ps ih =>
    obtain ⟨r,s⟩ := List.forall_mem_cons.mp e
    obtain ⟨a,b⟩ := ih s
    rw [List.length_cons,Nat.succ_mul ps.length,← Nat.add_assoc 1]
    cases part with
    | gap e =>
      exact ⟨congrArg Movement.Schedule.gap a,Nat.add_le_add b (Nat.le_add_left ..)⟩
    | win x plan ds =>
      obtain ⟨q,t⟩ := groups_spec (plan:=plan) d v h r.1 r.2.1
      simp only [schedule,layout,Queries.encodeLayout,q,a]
      exact ⟨trivial,Nat.add_le_add b (Nat.add_le_add_right t _)⟩

end Windows

end Orienteering.Binary
