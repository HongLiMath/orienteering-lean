import Orienteering.BinaryNetworkList

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {a₀ b₁ : V} {w : Nat} {inputs : List Fraction}


def generateBoards (T : Tables V) (N k : Nat) (s t : V) (nets : List (Program.Network V)) :=
  let w := registerWidth N k
  let hs := scales T k w s
  let p := visit (direct T k w (N+1) s t) hs.out
  let q := byRadii w (N+1) hs.out nets
  (⟨p.out++q.out,hs.work+p.work+q.work+4*(p.out.length+1)⟩ : Eval _)

def makeCost (N k : Nat) :=
  let w := registerWidth N k
  scalesCost N k w + visitCost (N*N) (Binary.directCost k w (N+1)) +
    radiiCost w (N+1) (networkCap Calibration.choice N) (N*N) (N*N) + 4*(N*N+1)

theorem Data.generate (h : Data k T I B) (ne : a₀ ≠ b₁) :
    let N := I.vertices.length
    let z := generateBoards T N k a₀ b₁ (networks I a₀ b₁)
    Paired (Copy (registerWidth N k)) z.out (graphs I a₀ b₁) ∧ z.work ≤ makeCost N k := by
  let N := I.vertices.length
  let w := registerWidth N k
  let hs := Binary.scales T k w a₀
  let f := direct T k w (N+1) a₀ b₁
  let g := Grid.build I a₀ b₁
  have a := register_ready N k
  obtain ⟨u,v⟩ := h.scales a₀ a.distances
  have l := Grid.guess_count I a₀
  have sp : ∀ p t, Holds (radiusBits k) p t → Copy w (f p).out (g t) ∧
      (f p).work ≤ Binary.directCost k w (N+1) := fun _ _ b => h.direct_spec a₀ b₁ a b
  obtain ⟨d,e⟩ := visit_spec u sp l
  obtain ⟨p,q⟩ := by_radii (networks_limits h.raw ne) (networks_size I a₀ b₁) u l a.scale
  have len : (visit f hs.out).out.length ≤ N*N := by
    rw [d.length,List.length_map]
    exact l
  constructor
  · rw [graphs_parts]
    exact d.append p
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add v e) q)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))

end Orienteering.Binary
