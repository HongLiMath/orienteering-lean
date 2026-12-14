import Orienteering.BitsCompiled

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


def emitBits (N b k : Nat) :=
  (b+1)*N + ((b+1)*k+radiusBits b+(1+radiusBits b)+1)

theorem Raw.emission (h : Raw b I) (a : V) (L : Labels V) (p : Loops.Proposal V)
    (len : (emitAt I a L p).emit.length ≤ k) :
    ArcSize (emitBits I.vertices.length b k) (emitAt I a L p) := by
  obtain ⟨i,j,act⟩ := p
  cases act with
  | link =>
    exact ⟨Size.zero _,(h.step a _ _).mono (by unfold emitBits; omega)⟩
  | walk y vs =>
    have u : vs.length ≤ k := by
      simp only [emitAt,route,List.length_cons,List.length_append,List.length_nil] at len
      omega
    have q := Nat.mul_le_mul_left (b+1) u
    have w := (h.travel a (L.vertex i) y vs).add (Size.two.mul (h.step a y (L.vertex j)))
    exact ⟨(h.value _).mono (Nat.le_add_right ..),w.mono (by unfold emitBits; omega)⟩

/-- A path length bound controls the arc costs even after relabeling
vertices by a parallel composition. -/
def Emitted (I : Instance V) (a : V) (net : Program.Network V) :=
  ∀ e ∈ net.arcs, ∃ (L : Labels V) (p : Loops.Proposal V),
    e.emit = (emitAt I a L p).emit ∧
    e.credit = (emitAt I a L p).credit ∧ e.cost = (emitAt I a L p).cost

theorem emitted_book (I : Instance V) (a y : V) (z : Book V) :
    Emitted I a (z.network I a y) := by
  intro e m
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,p,rfl,rfl,rfl⟩

theorem Emitted.combine {U W : Program.Network V} (f : Emitted I a U) (g : Emitted I a W) :
    Emitted I a (Program.Parallel.combine U W) := by
  intro e mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact f p m
  · obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact g p m

theorem Raw.emitted_arcs {net : Program.Network V} (h : Raw b I) (f : Emitted I a net)
    (len : ∀ e ∈ net.arcs, e.emit.length ≤ k) :
    ArcBounds (emitBits I.vertices.length b k) net := by
  intro e m
  obtain ⟨L,p,eq,cr,co⟩ := f e m
  have u := len e m
  rw [eq] at u
  unfold ArcSize
  rw [cr,co]
  exact h.emission a L p u

end Orienteering.Bits
