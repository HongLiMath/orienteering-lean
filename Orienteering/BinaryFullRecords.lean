import Orienteering.BinaryApproximation

namespace Orienteering.Binary

namespace Complete
open Bits Refine
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration (stepsize breadth level)
variable {k n m b : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B R : Rat} {p : Fraction}
    {S : Refined V} {s t x y : V}


theorem paired_member {U W : Type} {P : U → W → Prop} {us : List U} {ws : List W}
    (h : Paired P us ws) {w : W} (hw : w ∈ ws) : ∃ u ∈ us, P u w := by
  induction h with
  | nil => cases hw
  | cons p _ ih =>
    rcases List.mem_cons.mp hw with rfl | h'
    · exact ⟨_,List.mem_cons_self,p⟩
    obtain ⟨u,m,x⟩ := ih h'
    exact ⟨u,List.mem_cons_of_mem _ m,x⟩

/-- The calls to arm and radiusNet in the solver, before rounding.
The list depends on the two endpoints but on no comparison walk. -/
def build (T : Tables V) (k : Nat) (s t : V) (ok : Encoded T k) :=
  let u := subdivideData T k (stepsize Calibration.choice)
  let a := arm T u.out T.vertices.length k (sources ok) s t
  let z := visit (radiusNet Calibration.choice T u.out T.vertices.length k s t) a.out
  (⟨z.out,u.work+a.work+z.work+16*(k+1)⟩ : Eval _)

def buildCost (n k : Nat) :=
  subdivisionCost (stepsize Calibration.choice) n k+armCost n k+
    visitCost (n*n) (radiusNetCost Calibration.choice n k)+16*(k+1)

theorem build_poly : Bivariate buildCost := by
  intro n k pn pk
  have c := pn.plus (Poly.constant 1)
  have d := (((read_poly pk).plus (less_poly (pk.plus (Poly.constant 1)))).plus
    ((parts_poly pn pk).plus (Poly.constant 1))).plus (Poly.constant 8)
  have u := (visit_poly (pn.times pn) d).plus (((Poly.constant 16).times c).times c)
  exact (((subdivision_cost_poly _ pn pk).plus u).plus
    (visit_poly (pn.times pn) (radius_net_poly Calibration.choice pn pk))).plus
      ((Poly.constant 16).times (pk.plus (Poly.constant 1)))

theorem build_spec (d : Data k T I B) (ok : Encoded T k) (ne : s ≠ t) :
    let n := I.vertices.length
    let z := build T k s t ok
    Paired (NetworkCopy (registerWidth n k)) z.out
      ((Grid.radii I).map (Calibration.builder Calibration.choice I s t)) ∧
    z.work ≤ buildCost n k := by
  let u := subdivideData T k (stepsize Calibration.choice)
  have ready : Sources T u.out I.vertices.length k := by
    rw [← d.vertices]
    exact sources ok
  obtain ⟨f,c⟩ := d.subdivide_data (stepsize Calibration.choice)
  obtain ⟨a,w⟩ := arm_spec d f ready s t
  obtain ⟨e,v⟩ := d.all_radii f ne
  rw [networks_eq] at e
  let z := arm T u.out I.vertices.length k ready s t
  have h : z.out = batches Calibration.choice I s t := a
  have len := d.vertices
  have eq : build T k s t ok =
      let r := visit (radiusNet Calibration.choice T u.out I.vertices.length k s t) z.out
      (⟨r.out,u.work+z.work+r.work+16*(k+1)⟩ : Eval _) := by
    let F := fun m (r : Sources T u.out m k) =>
      let v := arm T u.out m k r s t
      let w := visit (radiusNet Calibration.choice T u.out m k s t) v.out
      (⟨w.out,u.work+v.work+w.work+16*(k+1)⟩ : Eval _)
    have swap (m : Nat) (hm : m = I.vertices.length) (r : Sources T u.out m k) :
        F m r = F I.vertices.length ready := by subst m; rfl
    exact swap _ (congrArg List.length len) (sources ok)
  rw [eq]
  dsimp only
  rw [h]
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c w) v) _⟩

/-- One list contains a copy of the very network certified by the
record proof for every non-forward simple comparison walk. -/
theorem build_covers (d : Data k T I B) (ok : Encoded T k) (ne : s ≠ t) :
    let z := build T k s t ok
    z.work ≤ buildCost I.vertices.length k ∧
    ∀ o, (route s t o).Nodup → ¬ Grid.Forward I s s t o →
      ∀ R, Grid.Maximum I s (Grid.pairs (route s t o)) R →
      ∃ a ∈ z.out, NetworkCopy (registerWidth I.vertices.length k) a
        (Calibration.builder Calibration.choice I s t R) ∧
        Landmarks.AtPath I (Calibration.builder Calibration.choice I) s t o R := by
  obtain ⟨p,c⟩ := build_spec d ok ne
  refine ⟨c,?_⟩
  intro o nd back r rad
  obtain ⟨a,m,h⟩ := paired_member p (List.mem_map.mpr ⟨r,(Grid.Maximum.guessed I rad).1,rfl⟩)
  exact ⟨a,m,h,Calibration.records Calibration.choice I s t ne o nd back r rad⟩

end Complete

end Orienteering.Binary
