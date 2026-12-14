import Orienteering.BitsAllFlows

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

def unitBits (N b : Nat) := b+(7+(N+1))

omit [DecidableEq V] in
theorem unit_size (I : Instance V) (h : Size b R) :
    Size (unitBits I.vertices.length b) (Grid.unit I R) :=
  h.div ((Size.nat (b := 7) (m := 128) (by decide)).mul (Size.index (Nat.le_refl _)))

def quantumBits (N b : Nat) := unitBits N b + Accuracy.scale N

omit [DecidableEq V] in
theorem quantum_size (I : Instance V) (h : Size b R) :
    Size (quantumBits I.vertices.length b) (stepSize I R) :=
  (unit_size I h).div (Size.index (Nat.le_refl _))

def plainBits (N b c : Nat) := b + extentBits N c + quantumBits N c

theorem Raw.field (h : Raw b I) (a x y : V) (R L : Rat) (lo hi : List V) :
    Raw b (Loops.field I a x y R L lo hi) :=
  (h.focus _ _).muted _

theorem Raw.whole_book (h : Raw b I) (cfg : Landmarks.Config) (a y : V) (R : Rat) :
    ∀ r ∈ (cfg.wholeBook I a y R).tasks, Raw b r.data := by
  intro r m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,z,lo,hi,i,j,rfl⟩ := cfg.queries_are_fields I a y R q mq
  exact h.field a x z R (extent I R) lo hi

def plainPrices (cfg : Landmarks.Config) (N b c : Nat) :=
  gridBits (cfg.tableOrder N) (plainBits N b c)

def plainPairs (cfg : Landmarks.Config) (I : Instance V) (a y : V) (R : Rat) :=
  let N := I.vertices.length
  let z := cfg.wholeBook I a y R
  let ps := (plainItems I a y R (extent I R) z.ports).out
  (plainTable ps (extent I R) (stepSize I R) (times N) (Accuracy.rounds N)).out

theorem Raw.plain_pair (h : Raw b I) (cfg : Landmarks.Config) (a y : V) (t : Size c R)
    (pair : (s,r) ∈ plainPairs cfg I a y R) :
    let B := plainPrices cfg I.vertices.length b c
    0 ≤ s ∧ s ≤ r ∧ Size B s ∧ Size B r := by
  let N := I.vertices.length
  let z := cfg.wholeBook I a y R
  have order := cfg.book_size I a y R
  have eq : (plainItems I a y R (extent I R) z.ports).out.map
      (Plain.query z.mesh (Accuracy.rounds N)) = z.queries :=
    items_eq I a y R (extent I R) (stepSize I R) z.ports
  have pm : (s,r) ∈ neighbors z.grid := by
    rw [← (plain_table_spec eq order).1]
    exact pair
  have size : ∀ q ∈ z.tasks, Raw (plainBits N b c) q.data :=
    fun q m => (h.whole_book cfg a y R q m).mono (by unfold plainBits; omega)
  have l : Size (plainBits N b c) z.limit :=
    (extent_size I t).mono (by unfold plainBits N; omega)
  have d : Size (plainBits N b c) z.mesh :=
    (quantum_size I t).mono (by unfold plainBits N; omega)
  exact endpoints_bound size order l d pm

end Orienteering.Bits
