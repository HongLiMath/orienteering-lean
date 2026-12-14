import Orienteering.BandIntegerFee

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Integral
open Recovery.Rounding Wood.Measure
/-- The same fractional list, with its occurrence indices, is passed
to rounding. Path extraction takes exactly the resulting arc list. -/
def execute (k : Nat) (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  let tree : Wood V := ⟨g.last.rep,Growth.edges g⟩
  let es := Flow.beginRow J x Z ds h g
  let r := roundFlow (width k h n) (query n) J tree (residual (Zone.charged J Z L) bs)
    Prod.fst es.out.zipIdx bs (Discount.amount (iterations ds n h))
  let t := Recovery.Pairing.pair r.out ds
  Growth.Meter.Result.mk t.out (es.work+r.work+t.work)

def rate (k : Nat) (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V)
    (ds : Pairs V) (h : Nat) (l : Rat) :=
  (convert k J x Z ds h (Growth.run J A l)).work

theorem output_and_work (k : Nat) (J : Instance V) (x : V) (A : V → Bool)
    (Z : Zone V) (ds : Pairs V) (h : Nat) (l : Rat) :
    let g := Growth.run J A l
    let t := execute k J x Z ds h g
    t.out = solve J x A l Z ds h ∧
    t.work = Flow.rate J x A Z ds h l + rate k J x A Z ds h l + Paths.rate J x A Z ds h l := by
  intro g t
  let z := convert k J x Z ds h g
  change (Recovery.Pairing.pair z.out ds).out = _ ∧
    (Flow.beginRow J x Z ds h g).work + z.work + (Recovery.Pairing.pair z.out ds).work = _
  have eq : z.out = Paths.rounded J x Z ds h g := convert_eq ..
  rw [eq]
  exact ⟨(Paths.paths_eq ..).trans (Shared.from_eq ..),rfl⟩

theorem bounded (k : Nat) :
    Calls.Bounded (rate (V:=V) k) k (fun n => fee k (ticks n+1) n) :=
  fun J _ _ Z _ _ p s a _ => convert_le J Z p s _ a

end Integral
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
