import Orienteering.BandAxisMixPrefix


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


def colored (I : Instance V) (f : Wood V) (x y v : V) :=
  let es := f.links.filter fun e => decide (e.1 ≠ y ∧ e.2 ≠ y)
  let a := linked I es v x
  (⟨a.out,a.work+8*(f.links.length+1)⟩ : Result Bool)

theorem colored_eq (I : Instance V) (f : Wood V) (x y v : V) :
    (colored I f x y v).out = Wood.paint I f x y v := by
  simp only [colored,linked_eq]
  rfl

def colorRate (n : Nat) := linkRate n+8*(n+1)

theorem colored_le (hi : I.vertices.length ≤ n) (h : f₀.links.length ≤ n) (x y v : V) :
    (colored I f₀ x y v).work ≤ colorRate n :=
  Nat.add_le_add (linked_le hi (Nat.le_trans (List.length_filter_le ..) h) v x)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ h))

def switchCheck (I : Instance V) (f g : Wood V) (x y : V) (e : V × V) :=
  let a := colored I g x y e.1
  let b := colored I g x y e.2
  let c := colored I f e.1 e.2 x
  let d := colored I f e.1 e.2 y
  (⟨a.out && !b.out && (c.out != d.out),a.work+b.work+c.work+d.work+8⟩ : Result Bool)

def replacement (I : Instance V) (f g : Wood V) (x y : V) :=
  let z := locate (switchCheck I f g x y) (Wood.oriented f)
  (⟨z.out,z.work+8*(f.links.length+1)⟩ : Result _)

theorem replacement_eq (I : Instance V) (f g : Wood V) (x y : V) :
    (replacement I f g x y).out = Wood.selectEdge I f g x y := by
  simp only [replacement,locate_eq,switchCheck,colored_eq,Wood.selectEdge]
  rfl

def replacementRate (n : Nat) :=
  let q := colorRate n
  (n+n)*(q+q+q+q+8+4)+1+8*(n+1)

theorem replacement_le (hi : I.vertices.length ≤ n) (a : f₀.links.length ≤ n)
    (b : f'.links.length ≤ n) (x y : V) :
    (replacement I f₀ f' x y).work ≤ replacementRate n := by
  have h : (Wood.oriented f₀).length ≤ n+n := by
    rw [Wood.oriented,List.length_append,List.length_map]
    exact Nat.add_le_add a a
  unfold replacement replacementRate
  refine Nat.add_le_add (locate_le h (fun e => ?_)) (Nat.mul_le_mul_left 8 (Nat.succ_le_succ a))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (colored_le hi b x y e.1) (colored_le hi b x y e.2))
    (colored_le hi a e.1 e.2 x)) (colored_le hi a e.1 e.2 y)) _

theorem color_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => colorRate (f N) :=
  (link_poly p).plus ((constant 8).times (p.plus (constant 1)))

theorem replacement_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => replacementRate (f N) :=
  let q := color_poly p
  let a := ((((q.plus q).plus q).plus q).plus (constant 8)).plus (constant 4)
  (((p.plus p).times a).plus (constant 1)).plus ((constant 8).times (p.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
