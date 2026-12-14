import Orienteering.BandAxisLinkCheck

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


def canTake (I : Instance V) (es : Pairs V) (x y : V) (e : V × V) :=
  let u := linked I (es.erase e) (Euler.other x e) y
  (⟨Euler.incident x e && u.out,u.work+10*(es.length+1)⟩ : Result _)

def cutPath (I : Instance V) (x y : V) (es : Pairs V) : Nat → Result (Pairs V)
  | 0 => ⟨es,1⟩
  | k+1 =>
    if x=y then ⟨es,3⟩ else
    let a := locate (canTake I es x y) es
    let w := a.work+12*(es.length+1)
    match a.out with
    | none => ⟨es,w⟩
    | some e =>
      let b := cutPath I (Euler.other x e) y (es.erase e) k
      ⟨b.out,w+b.work⟩

theorem cut_eq (I : Instance V) (x y : V) (es : Pairs V) (k : Nat) :
    (cutPath I x y es k).out = Gap.carve I x y es k := by
  induction k generalizing x es with
  | zero => rfl
  | succ k ih =>
    rw [cutPath,Gap.carve]
    split
    · rfl
    have a : (fun e => (canTake I es x y e).out) = Gap.takeable I es x y := by
      funext e; simp only [canTake,linked_eq,Gap.takeable]
    simp only [locate_eq,a]
    split <;> rename_i h <;> simp [h,ih]

def cutStep (n : Nat) := n*(linkRate n+10*(n+1)+4)+1+12*(n+1)

theorem cut_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n) (x y : V) (k : Nat) :
    (cutPath I x y es k).work ≤ k*cutStep n+3 := by
  induction k generalizing x es with
  | zero => simp [cutPath]
  | succ k ih =>
    have sub (e : V × V) : (es.erase e).length ≤ n :=
      Nat.le_trans List.erase_sublist.length_le len
    have h : (locate (canTake I es x y) es).work+12*(es.length+1) ≤ cutStep n :=
      Nat.add_le_add (locate_le len fun e => Nat.add_le_add (linked_le hi (sub e) _ _)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ len)))
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))
    rw [cutPath,Nat.succ_mul k]
    split
    · dsimp only; omega
    dsimp only
    split
    · dsimp only; omega
    next e _ =>
      have a := ih (sub e) (Euler.other x e)
      dsimp only
      omega

theorem cut_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => cutStep (f N) :=
  let q := p.plus (constant 1)
  ((p.times (((link_poly p).plus ((constant 10).times q)).plus (constant 4))).plus
    (constant 1)).plus ((constant 12).times q)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
