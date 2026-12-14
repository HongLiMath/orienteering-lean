import Orienteering.BinaryByRadius

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {a₀ b₁ : V} {w : Nat} {inputs : List Fraction}


def registerWidth (N k : Nat) :=
  outerWidth Calibration.choice N k + radiusBits k + width k +
    (Program.columns (N+1)+tickBits (N+1) (radiusBits k))

theorem register_ready (N k : Nat) : Ready k (registerWidth N k) (N+1) := by
  unfold registerWidth
  constructor <;> omega

theorem register_ge (N k : Nat) :
    outerWidth Calibration.choice N k ≤ registerWidth N k := by
  unfold registerWidth
  omega

def networks (I : Instance V) (s t : V) :=
  (Grid.radii I).map (fun R => (produce Calibration.choice I s t R).out)

theorem networks_eq (I : Instance V) (s t : V) :
    networks I s t = (Grid.radii I).map (Calibration.builder Calibration.choice I s t) := by
  change (Grid.radii I).map (generated (produce Calibration.choice I) s t) = _
  rw [produce_eq]

theorem networks_size (I : Instance V) (s t : V) :
    (networks I s t).length ≤ I.vertices.length*I.vertices.length := by
  rw [networks,List.length_map]
  exact Grid.radius_count _

theorem networks_limits (h : Raw k I) (ne : a₀ ≠ b₁) :
    ∀ net ∈ networks I a₀ b₁,
    ArcBounds (registerWidth I.vertices.length k) net ∧
      net.arcs.length ≤ networkCap Calibration.choice I.vertices.length := by
  rw [networks_eq]
  intro net m
  obtain ⟨R,r,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,l,u⟩ := builder_size Calibration.choice I a₀ b₁ ne R r
  have p := h.emitted_arcs (emitted_builder Calibration.choice I a₀ b₁ R) u
  exact ⟨fun e q => (p e q).mono (Nat.le_trans (Nat.le_add_left ..) (register_ge ..)),l⟩

theorem graphs_parts (I : Instance V) (s t : V) :
    graphs I s t =
      (Grid.guesses I s).map (Grid.build I s t) ++
        (networks I s t).flatMap fun z =>
          (Grid.guesses I s).map (Program.compile z (Grid.size I)) := by
  have e := congrFun (congrFun (Evaluation.generate_eq I (produce Calibration.choice I)) s) t
  rw [produce_eq] at e
  rw [graphs,e,networks_eq,List.flatMap_map]
  rfl

theorem graphs_limits (h : Raw k I) (ne : a₀ ≠ b₁) :
    ∀ g ∈ graphs I a₀ b₁, Limits (registerWidth I.vertices.length k)
      (outerRoom Calibration.choice I.vertices.length) g := by
  have e := congrFun (congrFun (Evaluation.generate_eq I (produce Calibration.choice I)) a₀) b₁
  rw [produce_eq] at e
  rw [graphs,e]
  exact fun _ m => (outer_limits h Calibration.choice ne m).mono (register_ge ..) (Nat.le_refl _)

end Orienteering.Binary
