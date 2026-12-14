import Orienteering.BitsInternal
namespace Orienteering.Bits

open Poly Growth Growth.Param Growth.Completion.Restricted.Series.Loops Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation Discount Refine
variable {N B L : Nat → Nat}

open Growth.Completion.Restricted.Series

open Calibration
variable {K : Nat → Nat}


theorem compiled_poly (f : Poly B) (p : Poly N) (k : Poly K) :
    Poly fun i => compiledBits (B i) (N i) (K i) :=
  (constant 0).plus ((f.plus (constant 1)).times (((constant 2).times p).times k))

theorem emit_poly (p : Poly N) (f : Poly B) (k : Poly K) :
    Poly fun i => emitBits (N i) (B i) (K i) :=
  let r := radius_poly f
  let j := f.plus (constant 1)
  (j.times p).plus ((((j.times k).plus r).plus ((constant 1).plus r)).plus (constant 1))

theorem direct_entries_poly (p : Poly N) (f : Poly B) :
    Poly fun i => directEntries (N i) (B i) :=
  let n := p.plus (constant 1)
  let d := n.plus (constant 1)
  let j := (f.plus (constant 1)).times p
  j.plus (((j.plus (radius_poly f)).plus (constant 1)).times (n.times (d.times d)))

theorem generated_bits_poly (σ : Calibration.Choice) : Bivariate (generatedBits σ) := by
  intro n b u v
  have k := composed (network_poly σ) u
  exact (direct_entries_poly u v).plus (compiled_poly (emit_poly u v k) (u.plus (constant 1)) k)

theorem shifted_poly (p : Poly B) (f : Poly L) :
    Poly fun i => shiftedBits (B i) (L i) :=
  let w := (p.plus p).plus (constant 1)
  (((f.plus w).plus (constant 1)).plus w).plus (constant 1)

theorem sub_entry_poly (σ : Calibration.Choice) : Bivariate (subEntryBits σ) := by
  intro n b u v
  let m := stepsize σ
  have p := composed (sub_poly m) u
  have r := subdivision_poly m v
  have k := composed (inner_poly (config σ)) p
  exact compiled_poly (shifted_poly r (emit_poly p r k)) (composed (width_poly m) u) k

end Orienteering.Bits
