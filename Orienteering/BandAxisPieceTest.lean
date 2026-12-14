import Orienteering.BandAxisMatchMasks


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




def partCheck (I : Instance V) (j : Nat) (flags levels : List (V → Bool)) (p : V → Bool) :=
  let t := two I.vertices.length j
  checkSome (fun b : V → Bool =>
    let a := checkAll (fun c : V → Bool =>
      ⟨decide (Wood.included I c b = true → Wood.included I p c = true →
        Wood.included I c p = true),3*t+6⟩) levels
    ⟨Wood.included I p b && a.out,t+a.work+4⟩) flags

omit [DecidableEq V] in
theorem part_check_eq (I : Instance V) (j : Nat) (flags levels : List (V → Bool))
    (p : V → Bool) : (partCheck I j flags levels p).out = isPiece I levels flags p := by
  simp only [partCheck,some_eq,check_out,isPiece]

def partRate (n j : Nat) :=
  spanWork n (two n j+spanWork n (3*two n j+6)+4)+2

omit [DecidableEq V] in
theorem part_check_le (hi : I.vertices.length ≤ n) (a : flags.length ≤ n)
    (b : levels.length ≤ n) (j : Nat) (p : V → Bool) :
    (partCheck I j flags levels p).work ≤ partRate n j := by
  have h := two_le hi j
  unfold partCheck partRate
  refine some_le a (fun _ => Nat.add_le_add_right (Nat.add_le_add h ?_) _)
  apply check_work b
  exact fun _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

def pieceList (I : Instance V) (j : Nat) (cs ds levels : List (V → Bool)) :=
  selectAll (fun p : V → Bool =>
    let a := partCheck I j cs levels p
    let b := partCheck I j ds levels p
    ⟨a.out || b.out,a.work+b.work+4⟩) levels

def pieceRate (n j : Nat) := spanWork n (partRate n j+partRate n j+4)

omit [DecidableEq V] in
theorem piece_list_le {cs ds : List (V → Bool)} (hi : I.vertices.length ≤ n)
    (a : cs.length ≤ n) (b : ds.length ≤ n) (h : levels.length ≤ n) (j : Nat) :
    (pieceList I j cs ds levels).work ≤ pieceRate n j := by
  unfold pieceList pieceRate
  exact select_work h (fun p => Nat.add_le_add_right (Nat.add_le_add
    (part_check_le hi a h j p) (part_check_le hi b h j p)) _)

theorem piece_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => pieceRate (f N) (g N) :=
  let t := span_poly p (((constant 2).times q).plus (constant 4))
  let r := span_poly p (((constant 3).times t).plus (constant 6))
  let a := (span_poly p ((t.plus r).plus (constant 4))).plus (constant 2)
  span_poly p ((a.plus a).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
