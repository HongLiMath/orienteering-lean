import Orienteering.BitsCoreTables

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


def landTableBits (cfg : Landmarks.Config) (N b l : Nat) :=
  cfg.order N + tableSize N (cfg.ticks N) + landDataBits cfg N b l

def LandTables (H : Nat) (cfg : Landmarks.Config) (I : Instance V) (a : V) (R : Rat) :=
  let N := I.vertices.length
  ∀ x y,
  (∀ lo hi, let J := Landmarks.localRewards I a x y R lo hi
    TableInput H (cfg.jobs J x y) (extent J cfg.width) (cfg.step N) (cfg.ticks N)) ∧
  ∀ w : Landmarks.Guess V,
    TableInput H (w.coreJobs cfg I a x y R) (extent I cfg.width) (cfg.step N) (cfg.ticks N)

theorem Raw.land_tables (h : Raw b I) (a : V) (t : Size l cfg.width)
    (le : landTableBits cfg I.vertices.length b l ≤ H) : LandTables H cfg I a R := by
  have cap := extent_size I t
  have mesh := t.div (Size.index (Nat.le_refl (cfg.factor I.vertices.length)))
  unfold LandTables
  intro N x y
  unfold landTableBits at le
  constructor
  · intro lo hi J
    have u : Raw b J := h.muted _
    have eq : J.vertices.length = I.vertices.length := rfl
    refine table_input (cfg.job_size J x y) (u.land_jobs x y cfg l) cap mesh ?_ ?_ ?_ ?_
    all_goals unfold landDataBits at *; try rw [eq]
    all_goals omega
  intro w
  unfold landDataBits at le
  refine table_input (b := b) (w.job_count cfg I a x y R (cfg.ticks I.vertices.length))
    ?_ cap mesh (by omega) (by omega) (by omega) (by omega)
  intro q m
  simp only [Landmarks.Guess.coreJobs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact (h.muted _).screen cfg x w
  · exact h

end Orienteering.Bits
