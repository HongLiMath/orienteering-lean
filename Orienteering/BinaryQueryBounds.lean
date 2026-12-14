import Orienteering.BinaryQueryData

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

theorem plan_size (a : Shape par N req.asQuery) :
    Evaluation.PlanSize req.asQuery.plan (N+par.M) :=
  ⟨Nat.zero_le _,Nat.le_trans a.gaps (Nat.le_add_left ..),
    Nat.le_trans (Nat.le_of_eq a.cuts) (Nat.le_add_right ..)⟩

theorem motion_size (a : Shape par N req.asQuery) (d : Movement.Corresponds par k l req L z θ) :
    Evaluation.SmallMotion z.motion (Evaluation.moveRoom par N) := by
  rw [d.motion]
  have h := Evaluation.motion_size req.data req.keep req.setting.x θ.1 θ.2 L
    req.asQuery.n req.asQuery.precision (Evaluation.areaTest par) a.units a.jobs a.links
  have s : req.data.vertices.length = N := a.size
  rw [s] at h
  exact h

def comparisons (k : Nat) := 16*(k+1)*(k*k+1)

def onePair (par : Parameters) (k N l : Nat) (u : Packet V)
    (ok : ∃ I B, Data k u.input.table I B) (q : Fraction) (z : Bundle V) :=
  let a := Reserves.candidates u.input.table k (N+par.M) (Evaluation.moveRoom par N)
    (Evaluation.testPrice par N) (countAt par N) (leftRings par) (rightRings par)
    k l ok u.plan q u.radius u.bases z
  (⟨a.out,comparisons k*(a.work+8*(par.M+1))⟩ : Eval _)

def oneCost (par : Parameters) (k N l : Nat) :=
  comparisons k*(Reserves.candidatesCost N k (N+par.M) (Evaluation.moveRoom par N)
    (Evaluation.testPrice par N) (countAt par N) (leftRings par) (rightRings par)
    k l+8*(par.M+1))

end Queries

end Orienteering.Binary
