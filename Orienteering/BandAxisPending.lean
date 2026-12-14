import Orienteering.BandAxisRecords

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

open Program Growth.Completion.Restricted.Series.Landmarks
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}


open Growth.Completion.Restricted.Series.Loops.Regions.Search

/-- Keep every test in the original obstruction and make explicit
which network is required to miss the comparison. -/
def PendingFor (I : Instance V) (G : Program.Builder V) :=
  ∃ a b, a ≠ b ∧ ∃ o, (route a b o).Nodup ∧ ¬ Grid.Forward I a a b o ∧
    ∃ R, Grid.Maximum I a (Grid.pairs (route a b o)) R ∧
      AllLight I a R radiusFactor chosen.fineDepth (route a b o) ∧
      ¬ AtPath I G a b o R ∧
      ∃ x y xs i j, List.IsInfix (route x y xs) (route a b o) ∧
        Strip.Small I a R (route x y xs) ∧
        (¬ Strip.Limited I a (Scales.outside R) (route x y xs)) ∧
        (¬ Scales.CanSeparate I a R (route x y xs)) ∧
        Strip.past I a i ⊆ Strip.past I a j ∧ Strip.Inside I a i j (route x y xs) ∧
        let J := Cuts.muted I (Scales.regionMask I a i j)
        Deficit chosen J a R x y xs ∧ Obstruction J a R x y xs (extraSlots/2+1)

theorem old_pending (I : Instance V) : PendingFor I (engine I) ↔ Pending I := Iff.rfl

theorem no_pending_for (I : Instance V) :
    ¬ PendingFor I (Calibration.builder Calibration.choice I) := by
  rintro ⟨a,b,ne,o,nd,back,R,rad,_,miss,_⟩
  exact miss (Calibration.records Calibration.choice I a b ne o nd back R rad)

/-- Every witness left unresolved by the old search has a record at
the very same endpoints, radius and number of steps in the new one. -/
theorem pending_covered (p : Pending I) :
    ∃ a b o R, ¬ AtPath I (engine I) a b o R ∧
      AtPath I (Calibration.builder Calibration.choice I) a b o R := by
  obtain ⟨a,b,ne,o,nd,back,R,rad,_,miss,_⟩ := p
  exact ⟨a,b,o,R,miss,Calibration.records Calibration.choice I a b ne o nd back R rad⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
