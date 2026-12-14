import Orienteering.SeriesFieldArcs
import Orienteering.FixedCosts

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}

variable {g : Rat}

open Accuracy (Scaled stepSize extent times rounds)

variable {γ : Rat} {lo hi : List V} {J₀ : Instance V} {mask : V → Bool}


open Poly

theorem composed {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun n => f (g n) := by
  obtain ⟨c,d,h⟩ := a
  have pow (k : Nat) : Poly fun n => (g n + 1)^k := by
    induction k with
    | zero => simp; exact constant 1
    | succ k ih =>
      simp only [Nat.pow_succ]
      exact ih.times (b.plus (constant 1))
  obtain ⟨C,D,le⟩ := (constant c).times (pow d)
  exact ⟨C,D,fun n => Nat.le_trans (h (g n)) (le n)⟩

theorem table_poly : Poly fun n => tableSize n (times n) :=
  (input.plus Accuracy.times_poly).plus (constant 2)

theorem flag_poly : Poly fun n => flagBound n (times n) :=
  ((constant 2).times (composed grid_poly table_poly)).times
    ((Accuracy.times_poly.plus (constant 1)).times input)

theorem ports_poly : Poly portTotal :=
  Poly.space.plus (input.times (input.times (flag_poly.times Poly.square)))

theorem fields_poly : Poly fieldsBound := by
  have p := ports_poly.plus (constant 2)
  exact p.times (p.times input)

theorem joint_poly : Poly jointSize := (fields_poly.plus Accuracy.times_poly).plus input

theorem arcs_poly : Poly arcsBound := by
  have p := ports_poly.plus (constant 2)
  have f := Poly.square.plus (p.times p)
  have c := combined_poly (constant 0) (constant 0) (constant 0) Accuracy.times_poly 1 4
  exact f.plus (fields_poly.times ((composed grid_poly joint_poly).times c))

def catalogWork (I : Instance V) (a : V) (R γ : Rat) :=
  let m := times I.vertices.length
  visits (fun x => visits (fun y =>
    gridScans (coreJobs I a x y γ (extent I R)) (extent I R) (stepSize I R) m)
      I.vertices) I.vertices

def fieldWork (I : Instance V) (a b : V) (R γ : Rat) :=
  let B := onlyFields I a b R γ
  catalogWork I a R γ + gridScans B.tasks B.limit B.mesh B.times

def scansBound (N : Nat) :=
  N*(N*gridScanBound (tableSize N (times N))) + gridScanBound (jointSize N)

theorem field_scans (I : Instance V) (a b : V) (R γ : Rat) :
    fieldWork I a b R γ ≤ scansBound I.vertices.length := by
  refine Nat.add_le_add ?_ (grid_scans (joint_size I a b R γ) _ _)
  apply visits_bound
  intro x _
  apply visits_bound
  intro y _
  exact grid_scans (core_size I a x y γ _ _) _ _

theorem field_scans_poly : Poly scansBound :=
  (input.times (input.times (composed scans_poly table_poly))).plus (composed scans_poly joint_poly)

theorem uniform_fields :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (R γ : Rat), 0 < R →
      ((onlyFields I a b R γ).network I a b).arcs.length + fieldWork I a b R γ ≤
        C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := arcs_poly.plus field_scans_poly
  exact ⟨C,d,fun _ _ I a b R γ pos =>
    Nat.le_trans (Nat.add_le_add (field_arcs I a b R γ pos) (field_scans I a b R γ)) (h _)⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
