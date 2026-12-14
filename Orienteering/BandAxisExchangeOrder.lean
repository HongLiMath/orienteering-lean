import Orienteering.BandAxisRotation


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


def rotationChoice (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) (x y : V) :=
  let w := guardRules j flags y
  let a := checkSome (Wood.Measure.leaf j f.links xs) w.out
  let z := if a.out then rotateTree I f levels flags j xs x y
                    else rotateTree I f levels flags j xs y x
  (⟨z.out,w.work+a.work+z.work+5⟩ : Result _)

theorem rotation_choice_eq (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) (x y : V) :
    (rotationChoice I f levels flags j xs x y).out = Wood.orient I f levels flags xs x y := by
  have h : (checkSome (Wood.Measure.leaf j f.links xs) (guardRules j flags y).out).out =
      Wood.expose f flags xs y := by
    simp only [some_eq,guardRules,select_out,leaf_out]
    rfl
  simp only [rotationChoice,h,Wood.orient]
  split <;> exact rotate_tree_eq ..

def rotationCost (n j : Nat) :=
  spanWork n (j+2)+(spanWork n (leafWork n j)+2)+rotateRate n j+5

theorem rotation_choice_le (a : Sizes I f₀ levels flags n) (hx : xs.length ≤ n)
    (spare : f₀.links.length+1 ≤ n) (j : Nat) (x y : V) :
    let z := rotationChoice I f₀ levels flags j xs x y
    z.out.1.links.length ≤ n ∧ z.out.2.length ≤ n+n ∧ z.work ≤ rotationCost n j := by
  have g := guard_le a.rules j y
  have c := some_le g.2 (leaf_work f₀.links a.links hx j)
  have more (u v : V) := rotate_tree_le a hx spare j u v
  unfold rotationChoice
  dsimp only
  split
  · have h := more x y
    exact ⟨h.1,h.2.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add g.1 c) h.2.2) _⟩
  · have h := more y x
    exact ⟨h.1,h.2.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add g.1 c) h.2.2) _⟩

theorem rotation_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => rotationCost (f N) (g N) :=
  let a := (((constant 4).times p).plus ((constant 2).times q)).plus (constant 10)
  let z := (span_poly (p.plus p) a).plus ((constant 12).times p)
  let h := (z.plus ((constant 6).times (p.plus p))).plus (constant 6)
  let u := (span_poly p (q.plus (constant 2))).plus ((span_poly p h).plus (constant 2))
  (u.plus (rotate_rate_poly p q)).plus (constant 5)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
