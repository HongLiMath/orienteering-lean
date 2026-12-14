import Orienteering.BinaryQueryBounds

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}

theorem pair_spec (v : Valid k u req) (ok : ∃ I B, Data k u.input.table I B)
    (a : Shape par N req.asQuery) (d : Movement.Corresponds par k l req L z θ)
    (tick : Holds k q η) :
    let y := onePair par k N l u ok q z
    let r := Evaluation.runPair par req.asQuery L η (countAt par N) θ
    y.out = r.out ∧ y.work ≤ oneCost par k N l := by
  obtain ⟨_,h⟩ := v.input.data
  have sz : req.data.vertices.length = N := a.size
  have hi := Rat.le_trans d.ordered.1 d.ordered.2
  have pl : Evaluation.PlanSize (V:=V) req.asQuery.plan (N+par.M) := plan_size a
  obtain ⟨eq,t⟩ := Reserves.candidates_spec (z:=z) (cfg:=req.asQuery.scheme)
    h ok d.records d.ordered.1 hi tick v.radius pl (motion_size a d)
    (Evaluation.testPrice par N) (countAt par N)
  rw [a.small,a.large] at eq t
  rw [sz] at t
  simp only [onePair,v.plan,v.bases]
  refine ⟨eq.trans ?_,Nat.mul_le_mul_left _ (Nat.add_le_add_right t _)⟩
  rw [d.motion]
  unfold Evaluation.runPair
  simp only [Evaluation.charged,a.size]
  rfl

end Queries

end Orienteering.Binary
