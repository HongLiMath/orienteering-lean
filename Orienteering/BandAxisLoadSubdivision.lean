import Orienteering.BandAxisMakeNodes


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


def useKeys (J : Instance V) (xs : List V) (e : xs = J.vertices) : Instance V :=
  { J with vertices := xs
           once := by rw [e]; exact J.once
           complete := by rw [e]; exact J.complete }

omit [DecidableEq V] in
theorem use_keys (J : Instance V) (xs : List V) (e : xs = J.vertices) :
    useKeys J xs e = J := by subst xs; rfl

def subdivision (I : Instance V) (m : Nat) : Result (Instance (Node V m)) :=
  let xs := makeNodes I m
  let y := loadMetric I m
  let eq : xs.out = y.out.vertices := by
    rw [show y.out = _ from (loaded_metric I m).1]; exact (node_spec I m).1
  ⟨useKeys y.out xs.out eq,2*xs.work+y.work+6⟩

def refineWork (m N : Nat) := 2*nodeWork m N + copyWork (orderSub m N) (48*N+1) 4 + 6

theorem subdivision_spec (I : Instance V) (m : Nat) :
    (subdivision I m).out = subdivide I m ∧
    (subdivision I m).work ≤ refineWork m I.vertices.length := by
  simp only [subdivision,use_keys,(node_spec ..).2,refineWork]
  exact ⟨(loaded_metric I m).1,
    Nat.add_le_add_right (Nat.add_le_add_left (loaded_metric I m).2 _) _⟩

theorem refine_poly (m : Nat) : Poly (refineWork m) :=
  (((constant 2).times (node_poly m)).plus (copy_poly (sub_poly m)
    (((constant 48).times input).plus (constant 1)) (constant 4))).plus (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
