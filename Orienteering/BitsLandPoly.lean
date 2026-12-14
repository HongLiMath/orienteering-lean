import Orienteering.BitsLandRequests
namespace Orienteering.Bits

open Poly Growth Growth.Param Growth.Completion.Restricted.Series.Loops Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation Discount Refine
variable {N B L : Nat → Nat}

open Growth.Completion.Restricted.Series

theorem extent_poly (h : Poly N) (v : Poly B) :
    Poly fun i => extentBits (N i) (B i) :=
  ((constant 4).plus (h.plus (constant 1))).plus v

theorem landmark_factor_poly (cfg : Landmarks.Config) : Poly cfg.factor :=
  (Landmarks.precision_poly (Landmark.all_poly cfg.n cfg.k)).plus (constant 1)

theorem land_price_poly (cfg : Landmarks.Config) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => landPriceBits cfg (N i) (B i) (L i) :=
  let u := l.plus (composed (landmark_factor_poly cfg) h)
  grid_bits_poly (composed cfg.order_poly h) ((a.plus (extent_poly h l)).plus u)

theorem single_poly {K : Nat → Nat} (h : Poly N) (a : Poly B) (l : Poly L) (z : Poly K) :
    Poly fun i => singleBits (N i) (B i) (L i) (K i) :=
  let p := composed landmark_rate_poly h
  let m := ((constant 3).times h).times h
  let t := h.plus (constant 1)
  let u := zone_bits_poly h t (constant 1) p a (extent_poly h l) z
  flow_bits_poly t (constant 1) p u m

def largeBits (q d N b : Nat) :=
  landRoundBits (Landmarks.settingFor q d 0) N b ((q+1)+radiusBits b)

theorem large_bits_poly (q d : Nat) : Bivariate (largeBits q d) := by
  intro n b u v
  have radius : Poly (fun i => radiusBits (b i)) :=
    (((v.plus v).plus (constant 1)).plus v).plus (constant 1)
  have width := (constant (q+1)).plus radius
  exact single_poly u v width (land_price_poly (Landmarks.settingFor q d 0) u v width)

end Orienteering.Bits
