import Orienteering.BandAxisScanSize

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable (c : Parameters) (I : Instance V) (a x y : V) (g ρ : Rat) (nn : 0 ≤ β)
    (w : Guess V) (P : V → Bool)

/-- Work of sampling the price grid and growing the forests once
the distances and rewards of this interior have been tabulated. -/
def readInterior :=
  let K := interior (space c I a x y g β nn w) x y ρ P
  let N := I.vertices.length
  Fields.catalog K w.fixed (coreJobs I K w) (ceiling c N g) (spacingAt c N g) (countAt c N)

def interiorWork (c : Parameters) (N : Nat) :=
  Fields.catalogCost N (countAt c N) (scanSize c N)

theorem readInterior_eq : (readInterior c I a x y g ρ nn w P).out =
    scanInterior c I a x y g β ρ nn w P :=
  Fields.catalog_eq ..

theorem readInterior_cost :
    (readInterior c I a x y g ρ nn w P).work ≤ interiorWork c I.vertices.length := by
  let K := interior (space c I a x y g β nn w) x y ρ P
  have eq : K.vertices = I.vertices := space_size c I a x y g nn w
  have b := Fields.catalog_le K w.fixed (core_size c w eq)
    (ceiling c I.vertices.length g) (spacingAt c I.vertices.length g)
  rw [eq] at b
  exact b

theorem interiorWork_poly : Poly (interiorWork c) :=
  Fields.catalog_poly (countAt_poly c) (scanSize_poly c)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
