import Orienteering.BandWindowPrepare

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
namespace Windows
open Scales Growth.Completion.Restricted.Series.Landmarks
variable {q E slots extra : Nat}
open Growth.Completion.Restricted.Series Growth.Cuts Reserve
variable (sc : Scales (extra+3) (variationFactor q) E)

abbrev Cost (V : Type) [DecidableEq V] (sc : Scales (extra+3) (variationFactor q) E) :=
  Instance V → V → Rat → Trial (Node V (subdivisions sc.fineDepth)) → Nat

def Bounded (fee : Cost V sc) (cap : Nat → Nat) :=
  ∀ (I : Instance V) (a : V) (R : Rat) e, fee I a R e ≤ cap I.vertices.length

variable {sc} {cap : Nat → Nat} {fee : Cost V sc}

def batch (fee : Cost V sc) (I : Instance V) (a : V) (R : Rat) :=
  Param.visits (fee I a R) (sc.trials I sc.fineDepth)

def batchCost (sc : Scales (extra+3) (variationFactor q) E) (cap : Nat → Nat) (n : Nat) :=
  sc.trialBound sc.fineDepth n * cap n

theorem batch_poly (sc : Scales (extra+3) (variationFactor q) E) (pc : Poly cap) :
    Poly (batchCost sc cap) := (sc.trial_poly sc.fineDepth).times pc

theorem batch_le (h : Bounded sc fee cap) (I : Instance V) (a : V) (R : Rat) :
    batch fee I a R ≤ batchCost sc cap I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (sc.trial_count I _))
  exact fun e _ => h I a R e

def libraries (fee : Cost V sc) (I : Instance V) (a : V) (R : Rat) :=
  let k := extra/2+1
  let pairs := pairsOf I.vertices I.vertices
  batch fee I a R +
    Param.visits (fun qs =>
      Param.visits (fun _ => batch fee (masked I a R (8*R) k qs) a R) pairs) (choices I k) +
    Param.visits (fun _ => batch fee I a R) pairs

def libraryCost (sc : Scales (extra+3) (variationFactor q) E) (cap : Nat → Nat) (n : Nat) :=
  let k := extra/2+1
  let all := (n*n)*batchCost sc cap n
  batchCost sc cap n + Refine.listBound (n*n) k * all + all

theorem library_poly (sc : Scales (extra+3) (variationFactor q) E) (pc : Poly cap) :
    Poly (libraryCost sc cap) := by
  have both := input.times input
  have all := both.times (batch_poly sc pc)
  exact ((batch_poly sc pc).plus ((Refine.list_poly both (extra/2+1)).times all)).plus all

theorem libraries_le (h : Bounded sc fee cap) (I : Instance V) (a : V) (R : Rat) :
    libraries fee I a R ≤ libraryCost sc cap I.vertices.length := by
  let k := extra/2+1
  have ps := Nat.le_of_eq (pairs_size I.vertices I.vertices)
  have cs : (choices I k).length ≤ Refine.listBound (I.vertices.length*I.vertices.length) k := by
    rw [choices,← pairs_size]; exact words_size ..
  refine Nat.add_le_add (Nat.add_le_add (batch_le h I a R) ?_) ?_
  · refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ cs)
    intro qs _
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ ps)
    exact fun _ _ => batch_le h (masked I a R (8*R) k qs) a R
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ ps)
  exact fun _ _ => batch_le h I a R

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
