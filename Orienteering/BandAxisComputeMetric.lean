import Orienteering.BandAxisBuildInner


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


/-- A maximum over the original coordinates. One pass suffices, even
when both endpoints of the new edge are interior subdivision vertices. -/
def readDistance (I : Instance V) (p q : Node V m) : List V → Result Rat
  | [] => ⟨0,1⟩
  | v::vs =>
    let t := readDistance I p q vs
    let d := Prune.Trim.gap (coordOf I p v) (coordOf I q v)
    ⟨if d ≤ t.out then t.out else d,t.work+48⟩

omit [DecidableEq V] in
theorem read_distance (I : Instance V) (p q : Node V m) (vs : List V) :
    (readDistance I p q vs).out =
      Growth.peak (fun v => Prune.Trim.gap (coordOf I p v) (coordOf I q v)) vs ∧
    (readDistance I p q vs).work = 48*vs.length+1 := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [readDistance,Growth.peak,ih.1,ih.2,List.length_cons,Nat.mul_succ]
    exact ⟨trivial,by first | trivial | omega⟩

def loadMetric (I : Instance V) (m : Nat) : Result (Instance (Node V m)) :=
  let J := subdivide I m
  let d := matrix J (fun p q => readDistance I p q I.vertices)
  let w := tabulate J 0 (fun x => ⟨J.w x,4⟩)
  let hd : d.out = J.d := by
    unfold d; rw [matrix_eq]
    exact funext fun p => funext fun q => (read_distance I p q _).1
  ⟨replaceData J d.out w.out hd (tabulated ..),d.work+w.work+4⟩

theorem loaded_metric (I : Instance V) (m : Nat) :
    (loadMetric I m).out = subdivide I m ∧
    (loadMetric I m).work ≤ copyWork (orderSub m I.vertices.length) (48*I.vertices.length+1) 4 := by
  let J := subdivide I m
  have len : J.vertices.length = orderSub m I.vertices.length := all_length ..
  rw [← len]
  refine ⟨by dsimp only [loadMetric]; apply replaceData_eq,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add
    (matrix_le J (fun p q => readDistance I p q I.vertices)
      (fun p q => Nat.le_of_eq (read_distance I p q _).2))
    (tab_le J (0:Rat) (fun x => ⟨J.w x,4⟩) (fun _ => Nat.le_refl _))) 4

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
