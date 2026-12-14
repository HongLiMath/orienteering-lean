import Orienteering.BitsRequests
namespace Orienteering.Bits

open Poly Growth Growth.Param Growth.Completion.Restricted.Series.Loops Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation Discount Refine
variable {N B L : Nat → Nat}

theorem subdivision_poly (m : Nat) (a : Poly B) :
    Poly fun i => subdivisionBits (B i) m :=
  let c := (((constant 3).times a).plus (constant (2*m))).plus (constant 3)
  (c.plus c).plus (constant 1)

theorem schedule_poly (d : Parameters) (h : Poly N) (l : Poly L) :
    Poly fun i => scheduleBits d (N i) (L i) :=
  let cap := (constant d.C).plus l
  let left := (constant (factor d.M d.F)).times (h.plus (constant 1))
  let right := composed (Carve.Precision.factor_poly d.M (4*Search.budget d.M d.K d.C)) h
  (left.plus cap).plus (cap.plus right)

theorem book_bits_poly (d : Parameters) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => bookBits d (N i) (B i) (L i) :=
  ((input_poly h a).plus (constant (2*d.M))).plus (schedule_poly d h l)

theorem endpoint_poly (d : Parameters) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => endpointBits d (N i) (B i) (L i) :=
  grid_bits_poly (composed (order_poly d) h) (book_bits_poly d h a l)

theorem request_poly (d : Parameters) (h : Poly N) (a : Poly B) (l : Poly L) :
    Poly fun i => requestBits d (N i) (B i) (L i) := by
  have book := book_bits_poly d h a l
  have slots := ((constant 3).times h).times h
  have rows := h.plus (constant 1)
  have jobs := constant (Evaluation.tasks d)
  have prec := (((constant 2).times h).times (composed (countAt_poly d) h)).plus (constant 1)
  have z := zone_bits_poly h rows jobs prec book book (endpoint_poly d h a l)
  exact flow_bits_poly rows jobs prec z slots

end Orienteering.Bits
