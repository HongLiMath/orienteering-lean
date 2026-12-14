import Orienteering.BandAxisCutColor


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


def reconnect (I : Instance V) (f : Wood V) (x y : V) (e : V × V) :=
  let g := colored I f e.1 e.2
  let a := g x
  let z := selectAll (fun w : V × V =>
    let u := g w.1
    let v := g w.2
    ⟨u.out == v.out,u.work+v.work+3⟩) f.links
  let t := if a.out then (x,y) else (y,x)
  (⟨(⟨f.name,t::z.out⟩ : Wood V),a.work+z.work+8⟩ : Result _)

def insertLink (I : Instance V) (f g : Wood V) (x y : V) :=
  let a := replacement I f g x y
  let u := if (x,y) ∈ Wood.oriented f then none else a.out
  let z := match u with
    | none => (⟨f,1⟩ : Result _)
    | some e => reconnect I f x y e
  (⟨z.out,a.work+z.work+18*(f.links.length+1)⟩ : Result _)

theorem insert_link_eq (I : Instance V) (f g : Wood V) (x y : V) :
    (insertLink I f g x y).out = Wood.insert I f g x y := by
  simp only [insertLink,replacement_eq,Wood.insert]
  by_cases m : (x,y) ∈ Wood.oriented f
  · simp [m]
  simp only [if_neg m]
  cases h : Wood.selectEdge I f g x y with
  | none => rfl
  | some e =>
    obtain ⟨u,v⟩ := e
    simp only [reconnect,select_out,colored_eq,Wood.replace]
    split <;> rfl

def reconnectRate (n : Nat) := colorRate n+spanWork n (colorRate n+colorRate n+3)+8

def insertRate (n : Nat) := replacementRate n+reconnectRate n+18*(n+1)

theorem reconnect_le (hi : I.vertices.length ≤ n) (hf : f₀.links.length ≤ n) (x y : V)
    (e : V × V) : (reconnect I f₀ x y e).work ≤ reconnectRate n := by
  have t := colored_le hi hf e.1 e.2
  unfold reconnect reconnectRate
  refine Nat.add_le_add_right (Nat.add_le_add (t x) ?_) _
  exact select_work hf (fun w => Nat.add_le_add_right (Nat.add_le_add (t w.1) (t w.2)) 3)

theorem insert_link_le (hi : I.vertices.length ≤ n) (a : f₀.links.length ≤ n)
    (b : f'.links.length ≤ n) (x y : V) :
    (insertLink I f₀ f' x y).work ≤ insertRate n := by
  have h (o : Option (V × V)) :
      (match o with
       | none => (⟨f₀,1⟩ : Result _)
       | some e => reconnect I f₀ x y e).work ≤ reconnectRate n := by
    cases o with
    | none => unfold reconnectRate; dsimp only; omega
    | some e => exact reconnect_le hi a x y e
  exact Nat.add_le_add (Nat.add_le_add (replacement_le hi a b x y) (h _))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ a))

theorem insert_rate_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => insertRate (f N) :=
  let q := color_poly p
  let w := (q.plus (span_poly p ((q.plus q).plus (constant 3)))).plus (constant 8)
  ((replacement_poly p).plus w).plus ((constant 18).times (p.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
