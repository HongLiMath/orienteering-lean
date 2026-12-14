import Orienteering.BinaryRoutedPoly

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

structure Job (V : Type) where
  region : ZoneTable V
  demands : List (V × V)

structure Specifies (k : Nat) (r : Job V) (g : Group V) : Prop where
  region : RegionData k r.region g.zone
  demands : r.demands = g.qs

def hub (x : V) (qs : List (V × V)) : V :=
  match qs with
  | [] => x
  | e::_ => e.1

def scale (k : Nat) := 4*(k+1)

def group (T : Tables V) (k b c l n j : Nat) (flags : List V) (x : V)
    (p : Fraction) (π : Fraction × Fraction) (r : Job V) :=
  let a := endpoints T k b c l n j flags r.region p r.demands π
  let v := Evaluation.oneMotion (hub x r.demands) a.out.left.paths a.out.right.paths
  (⟨v.out,a.work+scale k*(v.work+6)⟩ : Eval _)

theorem group_spec {r : Job V} (h : Data k T I B) (u : Holds c p L)
    (f : Forest.Flags k flags A) (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (sz : I.vertices.length ≤ n) (a : Specifies k r job) (e : job.qs.length ≤ l)
    (x : V) (j i : Nat) :
    let y := group T k b c l n j flags x p π r
    let z := Evaluation.moveGroup I A x θ.1 θ.2 L n l j i job
    y.out = z.out ∧ y.work ≤ scale k*z.work+endpointsCost k b c I.vertices.length l n j := by
  obtain ⟨⟨_,⟨_,lo⟩,⟨_,hi⟩⟩,v⟩ := endpoints_spec h a.region u f d pos ord e sz j
  simp only [group,Evaluation.moveGroup,Evaluation.priceGroup_eq,a.demands,lo,hi,
    Discount.Batch.solveGroup,hub,hubAt]
  constructor
  · rfl
  · rw [Nat.add_comm]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) v
    exact Nat.add_le_add_right (Nat.le_add_left ..) _
end Movement

end Orienteering.Binary
