import Orienteering.LeafRestored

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
namespace Restore
open Wood.Measure
variable {b : Nat}

/-- The base option and all choices for the omitted rule are
computed on the same record and the same virtual edges. -/
def sets (j : Nat) (J : Instance V) (g : Growth.Record V) (H : Pairs V)
    (p : Option (V → Bool)) := restoreRun j J H g.periods g.last p

def base (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V) :=
  let t := sets j J g H none
  let z := Recovery.recover J x y H g.periods t.out.1
  Growth.Meter.Result.mk z.out (t.work+z.work+4)

def deleted (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V)
    (H : Pairs V) (p : V → Bool) :=
  let t := sets j J g H (some p)
  let z := Growth.Meter.walk (fun d => Recovery.recover J x y H g.periods d.1) t.out.2
  Growth.Meter.Result.mk z.out (t.work+z.work+4)

theorem base_eq (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V) (H : Pairs V) :
    let us := Growth.Completion.keep J H g.periods
    (base j J x y g H).out =
      (plan J (J.d x) x y [] 0 [] H).choose J us (real J H g.periods us) := by
  simp only [base,sets,original_eq,Recovery.recover_eq]

theorem deleted_eq (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V)
    (H : Pairs V) (p : V → Bool) :
    (deleted j J x y g H p).out =
      Boundary.candidates J (plan J (J.d x) x y [] 0 [] H) g.periods g.last p := by
  simp only [deleted,sets,Growth.Meter.walk_out,Recovery.recover_eq]
  have eq : (restoreRun j J H g.periods g.last (some p)).out.2 =
      Boundary.stages J (plan J (J.d x) x y [] 0 [] H) g.periods g.last p :=
    restore_eq j J (plan J (J.d x) x y [] 0 [] H) _ _ _
  rw [eq]
  rfl

theorem sizes (j : Nat) (J : Instance V) (x y : V) (g : Growth.Record V)
    (H : Pairs V) (p : V → Bool) :
    let ls := (sets j J g H (some p)).out.2
    ls.length ≤ J.vertices.length ∧ ∀ d ∈ ls, d.1.length ≤ J.vertices.length := by
  let f := finish J H g.periods
  let vs := larger J H g.periods p
  let bs := blockList J g.periods g.last
  let ps := rules H g.periods
  have len : vs.length ≤ J.vertices.length := sweep_size f (Wood.exceptFor J ps p) _ _
  simp only [sets]
  have eq : (restoreRun j J H g.periods g.last (some p)).out.2 =
      Boundary.stages J (plan J (J.d x) x y [] 0 [] H) g.periods g.last p :=
    restore_eq j J (plan J (J.d x) x y [] 0 [] H) _ _ _
  rw [eq]
  change (Wood.views vs (Wood.plan J f bs ps vs)).length ≤ _ ∧
    ∀ d ∈ Wood.views vs (Wood.plan J f bs ps vs), d.1.length ≤ _
  rw [Wood.views_size]
  exact ⟨Nat.le_trans (removal_size J f bs ps _ _) len,
    fun d m => Nat.le_trans (view_sizes _ _ _ m) len⟩

end Restore
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
