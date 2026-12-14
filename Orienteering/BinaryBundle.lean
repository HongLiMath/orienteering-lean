import Orienteering.BinaryChangeRequest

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
variable {u : Input V} {entries : List (Request V)}
    {js : List Forest.InputJob} {η : Rat}

structure Bundle (V : Type) where
  prices : Fraction × Fraction
  records : Forest.Journal V × Forest.Journal V
  motion : Motion V

def bundle (par : Parameters) (k b c N : Nat) (u : Input V)
    (p : Fraction) (π : Fraction × Fraction) :=
  let t := Forest.both u.table k b u.flags π
  let v := request par k b c N u p π
  (⟨Bundle.mk π t.out v.out,t.work+v.work+6⟩ : Eval _)

def bundleCost (par : Parameters) (k b c N : Nat) :=
  Forest.bothCost k b + requestCost par k b c N+6

structure Corresponds (par : Parameters) (k b : Nat) (req : Request V)
    (L : Rat) (z : Bundle V) (θ : Rat × Rat) : Prop where
  prices : Forest.Two b z.prices θ
  ordered : 0 ≤ θ.1 ∧ θ.1 ≤ θ.2
  records : Forest.MatchesBoth req.data req.keep k b z.records θ
  motion : z.motion = (Evaluation.requestMotion par req.asQuery θ.1 θ.2 L).out

theorem bundle_spec (h : Describes k u req) (v : Holds c p L)
    (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M) :
    let y := bundle par k b c N u p π
    Corresponds par k b req L y.out θ ∧ y.work ≤ bundleCost par k b c N := by
  obtain ⟨_,z⟩ := h.data
  obtain ⟨r,t⟩ := Forest.both_spec z h.flags d
  obtain ⟨eq,w⟩ := request_spec h v d pos ord a e
  exact ⟨⟨d,⟨pos,ord⟩,r,eq⟩,Nat.add_le_add_right (Nat.add_le_add t w) _⟩

def grid (par : Parameters) (k N : Nat) (u : Input V) (p q : Fraction)
    (m : Nat) (js : List Forest.InputJob) :=
  let t := Forest.pricePairs k js p q m
  let v := visit (bundle par k (Forest.gridWidth k) k N u p) t.out
  (⟨v.out,t.work+v.work+6⟩ : Eval _)

def gridCost (par : Parameters) (k N : Nat) :=
  Forest.pairsCost k+visitCost (Param.gridCount k) (bundleCost par k (Forest.gridWidth k) k N)+6

theorem grid_spec (jobs : Forest.HasJobs k js (entries.map fun r => r.asQuery.task))
    (h : Describes k u req) (v : Holds k p L) (s : Holds k q η)
    (ticks : m ≤ k) (cnt : entries.length ≤ k)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M) :
    let y := grid par k N u p q m js
    Paired (Corresponds par k (Forest.gridWidth k) req L) y.out
      (Evaluation.pricePairs entries L η m).out ∧ y.work ≤ gridCost par k N := by
  obtain ⟨d,t,l⟩ := jobs.request_pairs v s ticks cnt
  obtain ⟨z,w⟩ := visit_mem
    (f:=bundle par k (Forest.gridWidth k) k N u p)
    (Q:=Corresponds par k (Forest.gridWidth k) req L)
    d l (fun _ _ m r=>bundle_spec h v r (pair_sign m).1 (pair_sign m).2 a e)
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add t w) _⟩
end Movement

end Orienteering.Binary
