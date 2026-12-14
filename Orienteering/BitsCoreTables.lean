import Orienteering.BitsTableSearch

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


def innerTableBits (d : Parameters) (N b l : Nat) :=
  order d N + scanSize d N + b + bookBits d N b l

theorem Raw.interior (h : Raw b I) (a x y : V) (g ρ : Rat) (nn : 0 ≤ β)
    (ok : Bounded d.M d.U w) (P : V → Bool) :
    Raw (queryBits d I.vertices.length b)
      (Search.interior (space d I a x y g β nn w) x y ρ P) := by
  let f := trim d I x g β w
  have z := (h.focus x f).common (axis I a x f) x (posts x y w) nn
  exact (z.mono (Nat.add_le_add_left (posts_bound x y ok) _)).muted _

def InnerTables (H : Nat) (d : Parameters) (I : Instance V) (a y : V)
    (g ρ : Rat) (nn : 0 ≤ β) :=
  let z := build d I a y g β ρ nn
  let N := I.vertices.length
  TableInput H z.tasks z.limit z.mesh (countAt d N) ∧
  ∀ x v w, Bounded d.M d.U w → ∀ P,
    let K := Search.interior (space d I a x v g β nn w) x v ρ P
    TableInput H (Search.coreJobs I K w) (Search.ceiling d N g) (spacingAt d N g) (countAt d N)

theorem Raw.inner_tables (h : Raw b I) (d : Parameters) (a y : V) (u : Size l g)
    (ρ : Rat) (nn : 0 ≤ β) (le : innerTableBits d I.vertices.length b l ≤ H) :
    InnerTables H d I a y g ρ nn := by
  unfold innerTableBits at le
  obtain ⟨data,cap,mesh⟩ := h.book d a y u ρ nn
  constructor
  · exact table_input (batch_order d I a y g ρ nn) data cap mesh
      (by omega) (by omega) (by omega) (by omega)
  intro x v w ok P K
  have eq : K.vertices = I.vertices := space_size d I a x v g nn w
  have ck := Search.core_size d w eq
  obtain ⟨c,e⟩ := schedule_size d I.vertices.length u
  unfold bookBits at le
  refine table_input (b := H) ck ?_ c e (by omega) (Nat.le_refl _) (by omega) (by omega)
  intro q m
  simp only [Search.coreJobs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact h.mono (by omega)
  · exact (h.interior a x v g ρ nn ok P).mono (by omega)

end Orienteering.Bits
