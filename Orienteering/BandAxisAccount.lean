import Orienteering.BandSearchResolve

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


open Carve.Band.Boundary
variable {p : V → Rat} {s : Settings V} {w : Guess V}

/-- The list used for the reversal estimate excludes transitions and
gaps. It is independent of the particular flow returned at a price. -/
def reversals : List (Part V) → Pairs V
  | [] => []
  | .gap _ :: ps => reversals ps
  | .win _ _ qs :: ps => qs ++ reversals ps

omit [DecidableEq V] in
theorem span_add (I : Instance V) (es qs : Pairs V) :
    Transport.span I (es ++ qs) = Transport.span I es + Transport.span I qs :=
  total_append ..

theorem account (I : Instance V) (s : Settings V) (w : Guess V) :
    (board s I w).width I s.a = (board s I w).progress s.p + correction s I ∧
    (board s I w).gain I = Transport.span I (reversals w.steps) - 2*correction s I := by
  cases w with
  | mk aa bb ps =>
    simp only [board]
    induction ps with
    | nil =>
      simp only [layout,Layout.progress,Layout.width,Layout.gain,reversals,Transport.span,total]
      grind
    | cons item ps ih =>
      cases item with
      | gap b => exact ih
      | win x w qs =>
        simp only [layout,Layout.progress,Layout.width,Layout.gain,reversals,span_add,Option.getD]
        grind

theorem exact_credit (I : Instance V) (s : Settings V) (w : Guess V) :
    (I.d s.a s.y - I.d s.a s.x) + (board s I w).gain I/2 =
      (s.p s.y - s.p s.x) + Transport.span I (reversals w.steps)/2 := by
  have h := (account I s w).2
  have twice (z : Rat) : z/2*2 = z := Rat.div_mul_cancel (by decide)
  have h₁ := twice ((board s I w).gain I)
  have h₂ := twice (Transport.span I (reversals w.steps))
  unfold correction at h
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
