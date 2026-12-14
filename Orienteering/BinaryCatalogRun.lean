import Orienteering.BinaryCatalogPorts

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}

/-- Both lists needed by the route table are built from the distance
and reward tables and three binary scale parameters. -/
def run (par : Parameters) (T : Tables V) (k : Nat) (orig v : V) (p q a : Fraction)
    (ok : Ready par T k orig v p q a) :=
  let b := ports par T k orig v p q a
  let r := Windows.execute par T k orig v p q b.out.2 ok
  (⟨Offers.mk b.out.1 [] r.out,b.work+r.work+6⟩ : Eval _)

def runCost (par : Parameters) (n k : Nat) :=
  portsCost par k n+Windows.execCost par n k+6

theorem run_spec (d : Data k T I B) (gp : Holds k p g) (bp : Holds k q β)
    (rp : Holds k a ρ) (par : Parameters) (orig v : V) (nn : 0 ≤ β)
    (ok : Ready par T k orig v p q a) :
    let z := run par T k orig v p q a ok
    z.out = Offers.mk (extraPorts par I orig g β ρ nn) []
      (Evaluation.emitted (build par I orig v g β ρ nn)) ∧
    z.work ≤ runCost par I.vertices.length k := by
  obtain ⟨e,h,t⟩ := ports_spec d gp bp rp par orig v nn
  unfold Ready at ok
  dsimp only [run] at ok ⊢
  generalize ht : (ports par T k orig v p q a).out.2 = ps at ok ⊢
  rw [ht] at h
  clear ht
  subst ps
  obtain ⟨eq,b⟩ := Windows.execute_spec d gp bp par orig v ρ nn ok
  simp only [eq,e]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add t b) _⟩

end Catalog

end Orienteering.Binary
