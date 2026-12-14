import Orienteering.BitsWalk

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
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


def ArcSize (b : Nat) (e : DP.Arc V) :=
  Size b e.credit ∧ Size b e.cost

def EntrySize (b : Nat) (p : DP.Entry V) :=
  Size b p.credit ∧ Size b p.cost

theorem ArcSize.mono (a : ArcSize b e) (h : b ≤ c) : ArcSize c e :=
  ⟨a.1.mono h,a.2.mono h⟩

theorem EntrySize.mono (a : EntrySize b p₀) (h : b ≤ c) : EntrySize c p₀ :=
  ⟨a.1.mono h,a.2.mono h⟩

theorem EntrySize.push (a : EntrySize b p₀) (h : ArcSize c e) :
    EntrySize (b+c+1) (DP.push p₀ e) :=
  ⟨a.1.add h.1,a.2.add h.2⟩

/-- This also applies to entries that will be discarded immediately. -/
theorem run_entry (t : DP.Run G₀ E p₀) (ini : Size j G₀.initial)
    (h : ∀ e ∈ E, ArcSize b e) :
    EntrySize (j+(b+1)*E.length) p₀ := by
  induction t with
  | init => exact ⟨ini.mono (Nat.le_add_right ..),Size.zero _⟩
  | skip e r ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact (ih (List.forall_mem_cons.mp h).2).mono (by omega)
  | take e r _ ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.mul_succ]
    exact ((ih v).push u).mono (by omega)

theorem expanded_entry (ini : Size j G₀.initial)
    (h : ∀ v ∈ e::E, ArcSize b v)
    (mem : p₀ ∈ DP.expand e (DP.table G₀ E)) :
    EntrySize (j+(b+1)*(E.length+1)) p₀ := by
  apply run_entry (E := e::E) _ ini h
  rcases List.mem_append.mp mem with m|m
  · exact .skip e (table_sound _ _ _ m)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    obtain ⟨m,u⟩ := List.mem_filter.mp hq
    exact .take e (table_sound _ _ _ m) (of_decide_eq_true u)

def TableEntries (c : Nat) (g : DP.Graph V) :=
  (∀ us, us ⊆ g.edges → us.length ≤ g.edges.length →
    ∀ p ∈ DP.table g us, EntrySize c p) ∧
  (∀ e us, e::us ⊆ g.edges → (e::us).length ≤ g.edges.length →
    ∀ p ∈ DP.expand e (DP.table g us), EntrySize c p)

theorem table_entries (ini : Size j G₀.initial)
    (h : ∀ v ∈ G₀.edges, ArcSize b v) (le : G₀.edges.length ≤ n) :
    TableEntries (j+(b+1)*n) G₀ := by
  constructor
  · intro us sub len u m
    exact (run_entry (table_sound _ _ _ m) ini (fun v l => h v (sub l))).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans len le)) _)
  · intro e us sub len u m
    exact (expanded_entry ini (fun v l => h v (sub l)) m).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans len le)) _)

end Orienteering.Bits
