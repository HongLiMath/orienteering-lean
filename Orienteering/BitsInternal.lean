import Orienteering.BitsGenerated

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
open Calibration
variable {σ : Calibration.Choice}
variable {js : List Job} {H D : Nat} {v : Job}

open Discount
variable {xs ys : List V} {es : List (V × V)} {bs : List (Discount.Block V)} {B : Rat}

variable {G₀ : DP.Graph V} {E : List (DP.Arc V)} {p₀ : DP.Entry V} {e : DP.Arc V}


def shiftedBits (b c : Nat) := c+(b+b+1)+1+(b+b+1)+1

omit [DecidableEq V] in
theorem Raw.shift (h : Raw b I) (a : V) (L : DP.Labels V) (n i j : Nat) (sz : ArcSize c e) :
    ArcSize (shiftedBits b c) (RouteTable.shift I a L n i j e) := by
  have val (v : Nat) : Size (b+b+1) (RouteTable.potential I a L i v) :=
    (h.dist _ _).sub (h.dist _ _)
  exact ⟨sz.1.mono (by unfold shiftedBits; omega),(sz.2.add (val _)).sub (val _)⟩

theorem Raw.between (h : Raw b I) (a : V) (L : DP.Labels V) (y : V) (z : Book V)
    (fit : FitsSize (z.network I a y) k) (i j n : Nat) (t : Rat) :
    let net := RouteTable.between I a L (z.network I a y) i j
    TableEntries (compiledBits (shiftedBits b (emitBits I.vertices.length b k)) n k)
      (Program.compile net n t) := by
  apply compiled_entries
  · intro v m
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp m
    exact h.shift a L _ i j (h.emitted_arcs (emitted_book I a y z) fit.paths w mem)
  · rw [RouteTable.between,List.length_map]
    exact fit.arcs

def innerEntryBits (d : Parameters) (N b n : Nat) :=
  let k := innerCap d N
  compiledBits (shiftedBits b (emitBits N b k)) n k

def subEntryBits (σ : Calibration.Choice) (N b : Nat) :=
  let m := stepsize σ
  innerEntryBits (config σ) (orderSub m N) (subdivisionBits b m) (widthSub m N)

def InnerDP (H : Nat) (σ : Calibration.Choice) (I : Instance V) :=
  ∀ (a y : V) (R : Rat) (pos : 0 < R) (mode : Mode),
    let m := stepsize σ
    let J := subdivide I m
    let z := (Calibration.draft σ I a y mode pos).makeBook J (.inl a) (.inl y)
    ∀ L i j,
      let net := RouteTable.between J (.inl a) L (z.network J (.inl a) (.inl y)) i j
      TableEntries H (Program.compile net (RouteTable.steps I m) R)

theorem Raw.inner_dp (h : Raw b I) (σ : Calibration.Choice)
    (le : subEntryBits σ I.vertices.length b ≤ H) : InnerDP H σ I := by
  unfold InnerDP
  intro a y R pos mode m J z L i j
  have f : FitsSize (z.network J (.inl a) (.inl y)) (innerCap (config σ) J.vertices.length) :=
    inner_size (config σ) J (.inl a) (.inl y) (σ.mesh R) (radiusOf R mode)
      (Calibration.valid σ mode pos).nn
  apply ((h.subdivision m).between (.inl a) L (.inl y) z f i j (RouteTable.steps I m) R).mono
  have eq : (subdivide I m).vertices.length = orderSub m I.vertices.length := all_length ..
  change innerEntryBits (config σ) (subdivide I m).vertices.length (subdivisionBits b m)
    (RouteTable.steps I m) ≤ H
  rw [eq,steps_eq]
  exact le

end Orienteering.Bits
