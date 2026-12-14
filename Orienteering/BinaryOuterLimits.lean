import Orienteering.BinaryLoad

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {I : Instance V} {a y₀ : V} [DecidableEq V] {b : Nat} {σ : Calibration.Choice}


def outerRoom (σ : Calibration.Choice) (N : Nat) :=
  let k := networkCap σ N
  let n := N+1
  n+k+Program.columns n+Program.passBound n k+(k+1)

def outerWidth (σ : Calibration.Choice) (N b : Nat) :=
  generatedBits σ N b + directBits N b + emitBits N b (networkCap σ N)

theorem outer_limits (h : Raw b I) (σ : Calibration.Choice) (ne : a ≠ y₀)
    (mem : g ∈ Program.family I (Calibration.builder σ I) (Grid.size I) a y₀) :
    Limits (outerWidth σ I.vertices.length b) (outerRoom σ I.vertices.length) g := by
  let N := I.vertices.length
  let d := networkCap σ N
  have z := builder_size σ I
  obtain ⟨f,l,u⟩ := Program.dimensions I _ (Nat.le_refl _) z ne mem
  have c := (Program.sizes I _ (Grid.size I) (Nat.le_refl _) a y₀ ne).2 g mem
  have r : Room (outerRoom σ N) g := by
    change g.sink ≤ (N+1)+d at f
    change g.edges.length ≤ Program.passBound (N+1) d at l
    change g.cap ≤ Program.columns (N+1) at c
    change Room ((N+1)+d+Program.columns (N+1)+Program.passBound (N+1) d+(d+1)) g
    exact ⟨by omega,by omega,by omega,fun e m => Nat.le_trans (u e m) (Nat.le_add_left ..)⟩
  refine ⟨r,?_,(h.outer_entries σ ne mem).mono
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))⟩
  intro v m
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨i,_,q⟩ := List.mem_flatMap.mp (Grid.mem_pass m)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp q
    exact (h.direct_arc a y₀ t i j).1.mono
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
  obtain ⟨R,rad,t⟩ := List.mem_flatMap.mp right
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp t
  obtain ⟨e,em,_,rfl⟩ := Program.pass_mem.mp (Grid.mem_pass m)
  have ar := h.emitted_arcs (emitted_builder σ I a y₀ R) (z a y₀ ne R rad).2.2
  exact (ar e em).1.mono (Nat.le_add_left ..)

end Orienteering.Binary
