import Orienteering.BandAxisTransit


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

variable {fs₁ fs₂ : List (Landmark.Proposal V)} {p₁ p₂ : Growth.Record V}
    {D₁ D₂ : Nat}


structure ListsAt (I : Instance V) [DecidableEq V] (t : Landmarks.Task V) (h : Nat) : Prop where
  counted : Landmarks.Counts I t h
  planned : PlanSize t.plan 1
  anchors : t.marks.length ≤ 2*t.samples+1

theorem ListsAt.anchors_le (h₀ : ListsAt I task h) (mem : f₂ ∈ task.entries I l) :
    f₂.anchors.length ≤ 2*task.samples+3 := by
  have u := h₀.anchors
  have a := Landmark.menu_shape (Landmark.rows_mem.mp mem)
  rcases a with e|e
  · rw [e,List.length_singleton]; omega
  rw [e,route,List.length_cons,List.length_append,List.length_singleton]
  omega

theorem ListsAt.size (h₀ : ListsAt I task h) (lo : 0 ≤ l) :
    (task.entries I l).length ≤ h ∧
      ∀ f ∈ task.entries I l, Landmark.units f ≤ h :=
  Landmark.units_bound _ (h₀.counted l lo)

def entryRoute (I : Instance V) (t : Landmarks.Task V) (l : Rat) (h : Nat)
    (f : Landmark.Proposal V) :=
  let z := auditedShort I (t.jobData I l) f t.goal h (2*t.samples+3)
  (⟨arcs z.out,z.work+12*(bulk z.out+1)⟩ : Result _)

theorem entry_route_eq (I : Instance V) (t : Landmarks.Task V) (l : Rat) (h : Nat)
    (f : Landmark.Proposal V) :
    (entryRoute I t l h f).out = t.paths I l f := by
  simp only [entryRoute,audited_short_eq,Landmarks.Task.paths,Landmark.shortAt,
    Landmarks.Task.jobData]

def entryRouteCost (N h k : Nat) :=
  Meter.limit N+clipRate N h (2*k+3)+12*(4*h+1)

theorem entry_route_le (a : ListsAt I task h) (lo : 0 ≤ l) (m : f₂ ∈ task.entries I l) :
    (entryRoute I task l h f₂).work ≤ entryRouteCost I.vertices.length h task.samples := by
  have z := (a.size lo).2 _ m
  have q := Landmark.short_count I (task.jobData I l) task.goal f₂
  simp only [entryRoute,audited_short_eq]
  exact Nat.add_le_add (audited_short_le I (d₁ := task.jobData I l) lo z _ _)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_trans q (Nat.mul_le_mul_left 4 z))))

theorem entry_route_poly {p : Nat → Nat} (a : Poly p) (k : Nat) :
    Poly fun N => entryRouteCost N (p N) k :=
  (Meter.limit_poly.plus (clip_poly a (2*k+3))).plus
    ((constant 12).times (((constant 4).times a).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
