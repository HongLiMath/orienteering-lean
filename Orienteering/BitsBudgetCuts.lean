import Orienteering.BitsTripPrices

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


variable {X : Type} {vs : List X} {f : X → Rat}

/-- Every balance during a scan which repeatedly replaces u by
u - cost(item). This includes all prefixes even if the actual
stopping test succeeds early. -/
def balances (f : X → Rat) (u : Rat) : List X → List Rat
  | [] => [u]
  | z :: zs => u :: balances f (u-f z) zs

theorem balance_size (t : Size j B) (h : ∀ v ∈ vs, Size b (f v)) :
    ∀ z ∈ balances f B vs, Size (j+(b+1)*vs.length) z := by
  induction vs generalizing j B with
  | nil =>
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact t.mono (Nat.le_add_right ..)
  | cons z zs ih =>
    intro v m
    obtain ⟨u,us⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.mul_succ]
    rcases List.mem_cons.mp m with rfl|m
    · exact t.mono (Nat.le_add_right ..)
    · exact (ih (t.sub u) us _ m).mono (by omega)

omit [DecidableEq V] in
theorem Raw.slice (h : Raw b I) (t : Size j B) (es : List (V × V)) :
    ∀ z ∈ balances (Discount.metric I) B es, Size (j+(b+1)*es.length) z :=
  balance_size t (fun _ _ => h.dist _ _)

def chopCost (I : Instance V) (t : Trip V) := DP.total (Discount.metric I) t.arcs

omit [DecidableEq V] in
theorem Raw.chop (h : Raw b I) (t : Size j B) (ts : List (Trip V))
    (le : ∀ v ∈ ts, v.arcs.length ≤ k) :
    ∀ z ∈ balances (chopCost I) B ts,
      ∀ es : List (V × V), es.length ≤ k → ∀ w ∈ balances (Discount.metric I) z es,
        Size (j+((b+1)*k+1)*ts.length+(b+1)*k) w := by
  have u : ∀ v ∈ ts, Size ((b+1)*k) (chopCost I v) :=
    fun v m => (h.metric v.arcs).mono (Nat.mul_le_mul_left _ (le v m))
  intro z m es l w e
  exact (h.slice (balance_size t u _ m) es _ e).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)

theorem Raw.snapshot (h : Raw b I) (A : V → Bool) (price : Size j g) (mesh : Size c η)
    (step : i ≤ k) :
    let fs := (Growth.run I A g).periods
    ∀ z ∈ balances (fun f : Frame V => f.move.1) ((i:Rat)*η) fs,
      Size (k+c+(growthBits I.vertices.length b j+1)*fs.length) z :=
  balance_size ((Size.index step).mul mesh) (h.moves A price)

end Orienteering.Bits
