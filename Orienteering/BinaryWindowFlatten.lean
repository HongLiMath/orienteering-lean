import Orienteering.BinaryWindowSchedule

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


def flatten : Movement.Schedule V → Eval (List (Movement.Job V))
  | .stop => ⟨[],1⟩
  | .gap rest =>
    let v := flatten rest
    ⟨v.out,v.work+8⟩
  | .win js _ rest =>
    let v := flatten rest
    ⟨js++v.out,v.work+8*(js.length+1)⟩

def flatCost (m : Nat) := 1+m*(8*(m+1))

omit [DecidableEq V] in
theorem flatten_out (vs : List V) (d : Layout V) :
    (flatten (Queries.encodeLayout vs d)).out = d.groups.map (Queries.encodeJob vs) := by
  induction d with
  | stop => rfl
  | gap _ _ ih => exact ih
  | win _ js _ _ _ _ ih =>
    simp only [Queries.encodeLayout,flatten,ih,Layout.groups,List.map_append]

theorem flatten_work (I : Instance V) (g : Rat) (D H : Nat) (zs vs : List V)
    (gap : V × V → Gap.Slot V) (y : V) (dev : V → Rat) (offset : Rat)
    (h : ∀ t ∈ ps, Short m t) :
    (flatten (Queries.encodeLayout vs (layout I g D H zs gap y dev offset ps))).work ≤
      1+ps.length*(8*(m+1)) := by
  induction ps with
  | nil => exact Nat.le_add_right ..
  | cons u ps ih =>
    obtain ⟨r,e⟩ := List.forall_mem_cons.mp h
    specialize ih e
    rw [List.length_cons,Nat.succ_mul ps.length,← Nat.add_assoc 1]
    cases u with
    | gap =>
      exact Nat.add_le_add ih (by omega : 8 ≤ 8*(m+1))
    | win x plan ds =>
      have z := (Evaluation.requests (plan:=plan) r.1 r.2.1 I g D H zs).1
      simp only [layout,Queries.encodeLayout,flatten,List.length_map]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.succ_le_succ z))

end Windows

end Orienteering.Binary
