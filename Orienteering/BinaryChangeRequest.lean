import Orienteering.BinarySchedule

namespace Orienteering.Binary

namespace Movement
open Bits Growth Flow
open Discount (Group Zone Trip)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Motion)
variable {k m n b c j l i w H N P J D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L : Rat} {p q : Fraction}
    {x : V} {flags : List V} {A : V → Bool} {R : ZoneTable V}
    {qs es : List (V × V)} {job : Group V} {jobs : List (Group V)}
    {layout : Layout V} {π : Fraction × Fraction} {θ : Rat × Rat}
variable {r : Job V} {rs : List (Job V)} {U W : Motion V}
open Evaluation (Request tasks windowsAt areaTest Shape)

variable {par : Parameters} {req : Request V} {s : Schedule V}

structure Input (V : Type) where
  table : Tables V
  flags : List V
  base : V
  schedule : Schedule V

structure Describes (k : Nat) (u : Input V) (req : Request V) : Prop where
  data : ∃ B, Data k u.table req.data B
  flags : Forest.Flags k u.flags req.keep
  base : u.base = req.setting.x
  schedule : Follows k u.schedule req.layout

def depth (par : Parameters) (N : Nat) := Discount.Carve.Precision.rounds N (countAt par N)

def request (par : Parameters) (k b c N : Nat) (u : Input V)
    (p : Fraction) (π : Fraction × Fraction) :=
  change u.table k b c (tasks par) (N+1) (depth par N) u.flags u.base p π u.schedule

def requestCost (par : Parameters) (k b c N : Nat) :=
  scale k*Evaluation.requestMotionCost par N+
    windowsAt par*endpointsCost k b c N (tasks par) (N+1) (depth par N)

theorem request_spec {u : Input V} (h : Describes k u req) (v : Holds c p L)
    (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M) :
    let y := request par k b c N u p π
    let z := Evaluation.requestMotion par req.asQuery θ.1 θ.2 L
    y.out = z.out ∧ y.work ≤ requestCost par k b c N := by
  obtain ⟨_,t⟩ := h.data
  have eq : req.data.vertices.length = N := a.size
  have units : req.layout.units ≤ tasks par := a.units
  have ct : req.layout.groups.length ≤ windowsAt par := a.jobs
  have o := Evaluation.motion_le a e pos (Rat.le_trans pos ord) L
  have r : Evaluation.requestMotion par req.asQuery θ.1 θ.2 L =
      Evaluation.changeLayout req.data req.keep req.setting.x θ.1 θ.2 L (N+1)
        (tasks par) (depth par N) (areaTest par) req.layout := by
    rw [Evaluation.requestMotion,a.rows,a.rounds]
    rfl
  rw [r] at o
  obtain ⟨g,w⟩ := change_spec t v h.flags d pos ord (by omega : req.data.vertices.length ≤ N+1)
    h.schedule units req.setting.x (depth par N) (areaTest par)
  rw [eq] at w
  simp only [request,h.base,r]
  exact ⟨g,Nat.le_trans w (Nat.add_le_add (Nat.mul_le_mul_left _ o) (Nat.mul_le_mul_right _ ct))⟩
end Movement

end Orienteering.Binary
