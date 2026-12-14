import Orienteering.BandAxisGrid

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

/-- All bounds are fixed across endpoints and guesses. In particular
F bounds the ratio of the boundary thickness to the error scale. -/
structure Parameters where
  M : Nat
  U : Nat
  D : Nat
  H : Nat
  K : Nat
  C : Nat
  F : Nat


def centres : List (Part V) → List V
  | [] => []
  | .gap _ :: ds => centres ds
  | .win _ q _ :: ds => q.starts ++ centres ds

def reach (c : Parameters) (g : Rat) :=
  rootRadius g + sampleTime c.M c.K c.C g + (c.K:Rat)*g + 4*g

/-- Only vertices capable of entering a flow zone or its reserve are
required to lie near a fine sample. Vertices elsewhere may be needed
for the forest that serves the gaps. -/
def trim (c : Parameters) (I : Instance V) (x : V) (g β : Rat) (w : Guess V) (v : V) :=
  decide (I.d x v ≤ envelope I β) &&
    (!(centres w.steps).any (fun u => decide (I.d u v ≤ reach c g)) ||
      Carve.keep I w.fine (sampleTime c.M c.K c.C g) v)

omit [DecidableEq V] in
theorem trim_iff (c : Parameters) (I : Instance V) (x : V) (g β : Rat) (w : Guess V) (v : V) :
    trim c I x g β w v ↔ I.d x v ≤ envelope I β ∧
    (∀ u ∈ centres w.steps, I.d u v ≤ reach c g →
      Cuts.Nearby I (sampleTime c.M c.K c.C g) w.fine v) := by
  simp only [trim,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Carve.keep_iff,
    Bool.not_eq_true',List.any_eq_false]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
