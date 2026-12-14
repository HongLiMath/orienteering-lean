import Orienteering.BandAxisTreePass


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


def rotateTree (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) (x y : V) :=
  let g := guardRules j flags y
  let a := treePass I f levels g.out j xs
  let ys := a.out.1
  let w := Wood.rejoin f ys y x
  let u := avoidRules j flags ys
  let c := treePass I w levels u.out j xs
  let d := treePass I f levels flags j ys
  let copies := spanWork f.links.length (4*ys.length+8)+6*c.out.2.length+12
  (⟨(w,c.out.2++d.out.2),g.work+a.work+u.work+c.work+d.work+copies⟩ : Result _)

theorem rotate_tree_eq (I : Instance V) (f : Wood V) (levels flags : List (V → Bool))
    (j : Nat) (xs : List V) (x y : V) :
    (rotateTree I f levels flags j xs x y).out = Wood.rotate I f levels flags xs x y := by
  simp only [rotateTree,tree_pass_eq,guardRules,avoidRules,select_out,Wood.rotate,
    Wood.protecting,Wood.avoiding]

def rotateRate (n j : Nat) :=
  spanWork n (j+2)+treePassRate n j+spanWork n (spanWork n j+2)+treePassRate n j+
    treePassRate n j+(spanWork n (4*n+8)+6*n+12)

theorem rotate_tree_le (a : Sizes I f₀ levels flags n) (hx : xs.length ≤ n)
    (spare : f₀.links.length+1 ≤ n) (j : Nat) (x y : V) :
    let z := rotateTree I f₀ levels flags j xs x y
    z.out.1.links.length ≤ n ∧ z.out.2.length ≤ n+n ∧ z.work ≤ rotateRate n j := by
  have g := guard_le a.rules j y
  have c := tree_pass_le (show Sizes I f₀ levels (guardRules j flags y).out n from
    ⟨a.vertices,a.links,a.blocks,g.2⟩) hx j
  let ys := (treePass I f₀ levels (guardRules j flags y).out j xs).out.1
  have h : ys.length ≤ n := c.1
  have e : (Wood.rejoin f₀ ys y x).links.length ≤ n :=
    Nat.le_trans (Payload.replace_le _ _ _ _) spare
  have u := avoid_le a.rules h j
  have v := tree_pass_le (show Sizes I (Wood.rejoin f₀ ys y x) levels (avoidRules j flags ys).out n
    from ⟨a.vertices,e,a.blocks,u.2⟩) hx j
  have r := tree_pass_le a h j
  have d : spanWork f₀.links.length (4*ys.length+8) ≤ spanWork n (4*n+8) :=
    Nat.add_le_add_right (Nat.mul_le_mul a.links
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _)) _
  refine ⟨e,?_,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add g.1 c.2.2) u.1) v.2.2) r.2.2) (Nat.add_le_add_right
      (Nat.add_le_add d (Nat.mul_le_mul_left _ v.2.1)) _)⟩
  simp only [rotateTree,List.length_append]
  exact Nat.add_le_add v.2.1 r.2.1

theorem rotate_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => rotateRate (f N) (g N) :=
  let a := tree_pass_poly p q
  let b := (span_poly p (q.plus (constant 2))).plus a
  let d := b.plus (span_poly p ((span_poly p q).plus (constant 2)))
  let t := span_poly p (((constant 4).times p).plus (constant 8))
  ((d.plus a).plus a).plus ((t.plus ((constant 6).times p)).plus (constant 12))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
