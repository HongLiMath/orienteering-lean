import Orienteering.BinaryCollectPairs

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

def allPairs (par : Parameters) (k N : Nat) (u : Packet V)
    (ok : ∃ I B, Data k u.input.table I B) (q : Fraction) (zs : List (Bundle V)) :=
  many (onePair par k N (Forest.gridWidth k) u ok q) zs

def allCost (par : Parameters) (k N : Nat) :=
  manyCost (gridCount k) (oneCost par k N (Forest.gridWidth k)) (Evaluation.pairBudget par N)

theorem all_pairs (v : Valid k u req) (ok : ∃ I B, Data k u.input.table I B)
    (a : Shape par N req.asQuery) (e : Evaluation.depthOf req.layout ≤ par.M)
    (d : Paired (Movement.Corresponds par k (Forest.gridWidth k) req L) zs steps)
    (l : steps.length ≤ gridCount k) (tick : Holds k q η) :
    let y := allPairs par k N u ok q zs
    let r := Evaluation.rawRows par req.asQuery L η (countAt par N) steps
    y.out = r.out ∧ y.work ≤ allCost par k N := by
  unfold allPairs allCost Evaluation.rawRows
  apply paired_collect d l
  intro z θ _ m
  obtain ⟨eq,t⟩ := pair_spec v ok a m tick
  have hi := Rat.le_trans m.ordered.1 m.ordered.2
  have len := (Evaluation.run_pair_le a rfl e m.ordered.1 hi L η).size
  exact ⟨eq,t,len⟩

end Queries

end Orienteering.Binary
