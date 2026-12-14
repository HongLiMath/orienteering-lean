import Orienteering.BitsEntries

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


def ArcBounds (b : Nat) (net : Program.Network V) :=
  ∀ e ∈ net.arcs, ArcSize b e

def compiledBits (b n k : Nat) := 0+(b+1)*(2*n*k)

omit [DecidableEq V] in
theorem compiled_entries {net : Program.Network V} (data : ArcBounds b net)
    (le : net.arcs.length ≤ k) (n : Nat) (u : Rat) :
    TableEntries (compiledBits b n k) (Program.compile net n u) := by
  apply table_entries (Size.zero 0) (b := b) _ (Nat.le_trans (Program.schedule_size net n u)
    (Nat.mul_le_mul_left _ le))
  intro e m
  obtain ⟨f,mf,_,rfl⟩ := Program.pass_mem.mp (Grid.mem_pass m)
  exact data f mf

def tickBits (n l : Nat) := l+(7+n)

theorem tick_size (n : Nat) (h : Size l t) : Size (tickBits n l) (Program.tick n t) :=
  h.div ((Size.nat (b := 7) (m := 128) (by decide)).mul (Size.index (Nat.le_refl _)))

theorem round_threshold (h : Size l t) (a : i ≤ Program.columns n) :
    Size (Program.columns n + tickBits n l) ((i:Rat)*Program.tick n t) :=
  (Size.index a).mul (tick_size n h)

def directBits (N b : Nat) := (b+1)*N + radiusBits b

theorem Raw.direct_arc (h : Raw b I) (a y : V) (t : Rat) (i j : Nat) :
    ArcSize (directBits I.vertices.length b) (Grid.arc I a y t i j) :=
  ⟨(h.value _).mono (Nat.le_add_right ..),(h.step a _ _).mono (Nat.le_add_left ..)⟩

def directEntries (N b : Nat) :=
  let n := N+1
  (b+1)*N+(directBits N b+1)*(n*((n+1)*(n+1)))

theorem Raw.direct_entries (h : Raw b I) (a y : V) (t : Rat) :
    TableEntries (directEntries I.vertices.length b) (Grid.build I a y t) := by
  apply table_entries (h.value [a]) (b := directBits I.vertices.length b) _ (Grid.schedule_size I a y t)
  intro e m
  have q := Grid.mem_pass m
  obtain ⟨i,_,z⟩ := List.mem_flatMap.mp q
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp z
  exact h.direct_arc _ _ _ _ _

omit [DecidableEq V] in
theorem TableEntries.mono (h : TableEntries b G₀) (le : b ≤ c) : TableEntries c G₀ :=
  ⟨fun us a d u m => (h.1 us a d u m).mono le,
    fun e us a d u m => (h.2 e us a d u m).mono le⟩

end Orienteering.Bits
