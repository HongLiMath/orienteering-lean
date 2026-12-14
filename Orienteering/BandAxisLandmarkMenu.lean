import Orienteering.BandAxisRowChoices


namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}


open Virtual
variable {choices leftSide rightSide pool₀ bank₀ : List (List (Trip V))} {E P Z F₀ : Nat}

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}
    {ports : List (Port V)} {draft : Draft V} {offers : List (Proposal V)}

open Calibration
variable {s₀ : Calibration.Choice} {hR : 0 < R} {mode : Mode} {pt₁ pt₂ : Node V m}

open Accuracy (times stepSize extent rounds)
variable {cnf : Series.Landmarks.Config} {guess : Series.Landmarks.Guess V}
    {points marks lo₀ hi₀ : List V} {wp : 0 < cnf.width}

open Carve.Band.Boundary.Whole.Sweep.Metered
variable {items : List (Plain V)} {pl : Plain V} {p₀ : Port V}

open Series.Landmarks
variable {ds₀ : List (Series.Landmarks.Guess V)} {fx : V → Bool}
   {price₀ : Rat} {key : Nat}

variable {d₁ : Landmark.Settings V} {f₂ f₃ : Landmark.Proposal V}
    {task : Landmarks.Task V} {lg : List (Landmark.Entry V)} {cheap : Bool}
    {m₁ m₂ n₁ n₂ : Nat} {edges₀ : Pairs V}


open Carve.Band.Boundary.Generate

def landMenu (I : Instance V) (d : Landmark.Settings V) (u v : V) (w : Rat) (n k : Nat) :=
  let y := enumerate I.vertices (2*k+1)
  let s := Landmark.localize I d u w
  let zs := y.out.filter (Landmark.allowed s u v)
  charged (y.work+64*(k+1)*(y.out.length+1))
    (collect (rowChoices I d u v w n (2*k+2)) zs)

theorem land_menu_eq (I : Instance V) (d : Landmark.Settings V) (u v : V) (w : Rat) (n k : Nat) :
    (landMenu I d u v w n k).out = Landmark.menu I d u v w n k := by
  simp only [landMenu,charged,(enumerate_eq ..).1,collect_out,row_choices_eq,
    Landmark.menu,Landmark.solve,Landmark.guesses,Refine.landmarks,List.flatMap_map]

def landMenuCost (n k N : Nat) :=
  let a := Refine.listBound N (2*k+1)
  wordCost N (2*k+1)+64*(k+1)*(a+1)+repeated a (choicesRate n (2*k+2) N)+4

theorem land_menu_le (ok : Prices d₁ I.vertices.length) (u v : V) (w : Rat) (n k : Nat) :
    Fits (landMenu I d₁ u v w n k) (landMenuCost n k I.vertices.length) := by
  have a := enumerate_eq I.vertices (2*k+1)
  have h := Refine.words_size I.vertices (2*k+1)
  simp only [landMenu,a.1]
  refine charge_le (Nat.add_le_add a.2 (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)))
    (fits_collect (Nat.le_trans (List.length_filter_le ..) h) (fun ys m =>
      row_choices_le ok u v w n ?_))
  exact Nat.succ_le_succ (Landmark.word_length (List.mem_filter.mp m).1)

theorem land_menu_poly (n k : Nat) : Poly (landMenuCost n k) :=
  let a := Refine.list_poly input (2*k+1)
  let b := (word_poly input (2*k+1)).plus ((constant (64*(k+1))).times (a.plus (constant 1)))
  (b.plus (repeated_poly a (choices_rate_poly n (2*k+2)))).plus (constant 4)

def makeEntries (I : Instance V) (task : Landmarks.Task V) (l : Rat) :=
  let d := Landmark.base I task.fixed l task.u task.width
  let y := landMenu I d task.u task.v task.width task.pairs task.samples
  let out := y.out.filterMap fun t => if t.1 = task.marks then some t.2 else none
  (⟨out,y.work+16*(task.samples+1)*(y.out.length+1)⟩ : Result _)

theorem make_entries_eq (I : Instance V) (task : Landmarks.Task V) (l : Rat) :
    (makeEntries I task l).out = task.entries I l := by
  simp only [makeEntries,land_menu_eq,Landmarks.Task.entries,Landmark.rowsAt]

def entriesCost (n k N : Nat) :=
  let a := landMenuCost n k N
  a+16*(k+1)*(a+1)

theorem make_entries_le (I : Instance V) (task : Landmarks.Task V) (lo : 0 ≤ l) :
    (makeEntries I task l).work ≤ entriesCost task.pairs task.samples I.vertices.length := by
  have h := land_menu_le (I := I)
    (d₁ := Landmark.base I task.fixed l task.u task.width)
    ⟨rfl,rfl,lo⟩ task.u task.v task.width task.pairs task.samples
  exact Nat.add_le_add h.work (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.size))

theorem entries_poly (n k : Nat) : Poly (entriesCost n k) :=
  let a := land_menu_poly n k
  a.plus ((constant (16*(k+1))).times (a.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
