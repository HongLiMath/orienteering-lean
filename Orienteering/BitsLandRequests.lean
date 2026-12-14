import Orienteering.BitsLandPrices

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}

def singleBits (N b c l : Nat) :=
  let p := Landmark.rate N
  let m := frameRoom N
  flowBits (zoneBits N (N+1) 1 p b (extentBits N c) l) (N+1) 1 p m

/-- The set of pins, the history and the requested edge are unrestricted.
The bound therefore persists across all passes of logEdges. -/
def AttemptBounds (B : Nat) (I : Instance V) (A : V → Bool) (t : Rat) (u : V) (w : Rat) :=
  ∀ (pins : List V) (es : List (V × V)) (e : V × V) (j : Nat),
    let d := Landmark.setting I (Landmark.base I A t u w) u w pins
    zoneBound B I d.fixed d.radius (Landmark.reduce d.zone es)
      [e] d.count 1 d.precision j d.price

theorem Raw.single (h : Raw b I) (A : V → Bool) (u : V) (pos : 0 ≤ t)
    (price : Size l t) (a : Size c R) :
    AttemptBounds (singleBits I.vertices.length b c l) I A t u R := by
  intro pins es e j d
  have h₀ := h.zone_trace d.fixed price pos (extent_size I a) (Landmark.reduce d.zone es)
    (Nat.le_succ _) (qs := [e]) (Nat.le_refl _) (Landmark.rate I.vertices.length) j
  exact FlowTrace.bound h₀ (Nat.le_refl _)

def landRoundBits (cfg : Landmarks.Config) (N b c : Nat) :=
  singleBits N b c (landPriceBits cfg N b c)

def GuessBounds (B : Nat) (I : Instance V) (cfg : Landmarks.Config)
    (x y : V) (u : Landmarks.Guess V) (s : Rat) :=
  let task := u.taskOf cfg x y
  AttemptBounds B (u.data cfg I x) task.fixed s task.u task.width

theorem Raw.guess_at (h : Raw b I) (x y : V) (a : Size c cfg.width)
    (pair : (s,r) ∈ (gridForGuesses cfg I x y (landmarkGuesses I cfg.k).out).out)
    (u : Landmarks.Guess V) :
    let B := landRoundBits cfg I.vertices.length b c
    GuessBounds B I cfg x y u s ∧ GuessBounds B I cfg x y u r := by
  obtain ⟨lo,ord,z,v⟩ := h.land_pair x y a pair
  have data := h.screen cfg x u
  let A := (u.taskOf cfg x y).fixed
  exact ⟨data.single A u.u lo z a,data.single A u.u (Rat.le_trans lo ord) v a⟩

end Orienteering.Bits
