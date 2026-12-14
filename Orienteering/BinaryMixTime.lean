import Orienteering.BinaryCutTime

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

def widthAt (c m j n : Nat) := m+j+(c+1)*n

def atTime (c m j n : Nat) (q : Fraction) (i : Nat) (fs : List (Period V)) :=
  let t := timesIndex (m+j) i q
  let d := cut (widthAt c m j n) t.out fs
  (⟨d.out,t.work+d.work+6⟩ : Eval _)

def timeCost (c m j n : Nat) := scaleCost (m+j)+cutCost (widthAt c m j n) n+6

theorem at_time (r : Paired (AtPeriod I c) fs gs) (e : gs.length ≤ n)
    (v : Holds j q η) (l : i ≤ m) :
    let z := atTime c m j n q i fs
    Paired (AtPeriod I c) z.out (Evaluation.timed ((i:Rat)*η) gs).out ∧
      z.work ≤ timeCost c m j n := by
  have h := timesIndex_holds v l (Nat.le_refl _)
  obtain ⟨u,w⟩ := cut_spec (w:=widthAt c m j n) r h
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _)
  have cost := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) 1)
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add (timesIndex_work ..) cost) _⟩

def complete (T : Tables V) (k n h : Nat) (es : List (V × V)) (fs : List (Period V)) :=
  let a := Rounding.scanLinks T (Wood.empty V) es
  let z := Rounding.scanLinks T a (treeLinks fs)
  (⟨z,Rounding.scanCost k h+Rounding.scanCost k n+6*(fs.length+1)⟩ : Eval _)

def completeCost (k n h : Nat) := Rounding.scanCost k h+Rounding.scanCost k n+6*(n+1)

theorem complete_spec (u : Data k T I B) (r : Paired (AtPeriod I c) fs gs)
    (e : gs.length ≤ n) (_sz : es.length ≤ h) :
    (complete T k n h es fs).out = Completion.finish I es gs ∧
      (complete T k n h es fs).work ≤ completeCost k n h := by
  simp only [complete,Completion.finish,Completion.seed,Rounding.scan_eq u,tree_eq r,r.length]
  exact ⟨trivial,Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ e)) _⟩
end Mixing

end Orienteering.Binary
