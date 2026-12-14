import Orienteering.BinaryQueryGrid

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}

def number (par : Parameters) (k N : Nat) :=
  Evaluation.repeated (gridCount k) (Evaluation.pairBudget par N)

theorem rows_length (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M)
    (len : (Evaluation.pricePairs entries L η (countAt par N)).out.length ≤ gridCount k) :
    (Evaluation.rawRows par req.asQuery L η (countAt par N)
      (Evaluation.pricePairs entries L η (countAt par N)).out).out.length ≤ number par k N := by
  apply Evaluation.Fits.size
  unfold Evaluation.rawRows number
  apply Evaluation.fits_collect len
  intro θ mem
  have r := Flow.pair_sign mem
  exact Evaluation.run_pair_le a rfl e r.1 (Rat.le_trans r.1 r.2) L η

theorem trace (a : Shape par N req.asQuery) (entries : List (Request V)) (L η : Rat)
    (t : DP.Arc V) (mem : t ∈ (Evaluation.rawRows par req.asQuery L η (countAt par N)
      (Evaluation.pricePairs entries L η (countAt par N)).out).out) :
    t.emit.length ≤ Evaluation.traceCap par N := by
  simp only [Evaluation.pricePairs,Discount.Carve.Band.Boundary.Whole.Sweep.Metered.Fields.table_eq,
    Evaluation.raw_eq] at mem
  exact Evaluation.emit_bound a _ L η t mem

def lower (u : Packet V) (k : Nat) (e : DP.Arc V) :=
  (⟨submit u.start u.stop u.tip u.restore e,comparisons k*(e.emit.length+1)⟩ : Eval _)

theorem lower_eq (v : Valid k u req) (t : DP.Arc V) :
    (lower u k t).out = (Evaluation.lowerRow req.asQuery t).out := by
  simp only [lower,v.start,v.stop,v.tip,v.back]
  rfl

end Queries

end Orienteering.Binary
