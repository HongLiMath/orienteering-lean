import Orienteering.BandAxisRebuildLevels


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

open Wood.Measure

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}



variable {s₀ : Growth.Record V} {f₂ : Wood V} {g₁ : List (Frame V)}


def treePass (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) :=
  let t := Wood.Measure.evaluate j I f levels flags xs xs.length
  (⟨t.out,t.work+2*xs.length+3⟩ : Result _)

theorem tree_pass_eq (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) :
    (treePass I f levels flags j xs).out = (f.survivors flags xs,Wood.plan I f levels flags xs) := by
  simp only [treePass,Wood.Measure.evaluate_eq,Wood.survivors,Wood.plan]

def treePassRate (n j : Nat) := Wood.Measure.limit n j+2*n+3

theorem tree_pass_le (a : Sizes I f₀ levels flags n) (hx : xs.length ≤ n) (j : Nat) :
    let z := treePass I f₀ levels flags j xs
    z.out.1.length ≤ n ∧ z.out.2.length ≤ n ∧ z.work ≤ treePassRate n j := by
  have h := Wood.Measure.evaluate_spec a hx j
  exact ⟨h.2.1,h.2.2.1,Nat.add_le_add_right (Nat.add_le_add h.2.2.2 (Nat.mul_le_mul_left _ hx)) _⟩

theorem tree_pass_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => treePassRate (f N) (g N) :=
  ((Wood.Measure.limit_poly p q).plus ((constant 2).times p)).plus (constant 3)

def guardRules (j : Nat) (flags : List (V → Bool)) (y : V) :=
  selectAll (fun p => ⟨!p y,j+2⟩) flags

def avoidRules (j : Nat) (flags : List (V → Bool)) (xs : List V) :=
  selectAll (fun p : V → Bool => ⟨!(xs.any p),spanWork xs.length j+2⟩) flags

omit [DecidableEq V] in
theorem guard_le (h : flags.length ≤ n) (j : Nat) (y : V) :
    (guardRules j flags y).work ≤ spanWork n (j+2) ∧ (guardRules j flags y).out.length ≤ n := by
  unfold guardRules
  refine ⟨select_work h (fun _ => Nat.le_refl _),?_⟩
  rw [select_out]
  exact Nat.le_trans (List.length_filter_le ..) h

omit [DecidableEq V] in
theorem avoid_le (h : flags.length ≤ n) (hx : xs.length ≤ n) (j : Nat) :
    (avoidRules j flags xs).work ≤ spanWork n (spanWork n j+2) ∧
      (avoidRules j flags xs).out.length ≤ n := by
  unfold avoidRules
  refine ⟨select_work h (fun _ => ?_),?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _) _
  · rw [select_out]
    exact Nat.le_trans (List.length_filter_le ..) h

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
