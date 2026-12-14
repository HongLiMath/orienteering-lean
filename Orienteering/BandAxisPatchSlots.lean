import Orienteering.BandAxisSlotPair
import Orienteering.BandAxisViaChord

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


def fixSlot (I : Instance V) (es : Pairs V) (gap : Gap.Slot V) :=
  let a := findPair I gap es
  let ds := Gap.part gap es
  let w := cutPath I a.out.1 a.out.2 ds ds.length
  (⟨(a.out.2,gap.r) :: (gap.l,a.out.1) :: w.out,
    a.work+w.work+32*(es.length+1)⟩ : Result (Pairs V))

def fixSlots (I : Instance V) (es : Pairs V) : List (Gap.Slot V) → Result (Pairs V)
  | [] => ⟨es,1⟩
  | g::gs =>
    let a := fixSlot I es g
    let b := fixSlots I (Gap.restOf g es) gs
    ⟨a.out++b.out,a.work+32*(es.length+2)+b.work⟩

theorem slots_eq (I : Instance V) (es : Pairs V) (gs : List (Gap.Slot V)) :
    (fixSlots I es gs).out = Gap.repair I es gs := by
  induction gs generalizing es with
  | nil => rfl
  | cons z gs ih =>
    simp only [fixSlots,fixSlot,find_pair_eq,cut_eq,ih,Gap.repair,Gap.patch]

def patchRate (n : Nat) :=
  pairRate n+(n*cutStep n+3)+32*(n+1)+32*(n+2)

theorem slots_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (gs : List (Gap.Slot V)) : (fixSlots I es gs).work ≤ gs.length*patchRate n+1 := by
  induction gs generalizing es with
  | nil => simp [fixSlots]
  | cons z gs ih =>
    have m : (Gap.part z es).length ≤ n := Nat.le_trans (List.length_filter_le ..) len
    have c (x y : V) := Nat.le_trans (cut_le hi m x y (Gap.part z es).length)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _)
    have h : (fixSlot I es z).work+32*(es.length+2) ≤ patchRate n := by
      unfold fixSlot
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (find_pair_le hi len z) (c _ _))
        (Nat.mul_le_mul_left 32 (Nat.succ_le_succ len)))
        (Nat.mul_le_mul_left 32 (Nat.add_le_add_right len _))
    specialize ih (es := Gap.restOf z es) (Nat.le_trans (List.length_filter_le ..) len)
    rw [fixSlots,List.length_cons,Nat.succ_mul gs.length (patchRate n)]
    dsimp only
    omega

theorem patch_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => patchRate (f N) :=
  let a := (p.times (cut_poly p)).plus (constant 3)
  (((pair_rate_poly p).plus a).plus ((constant 32).times (p.plus (constant 1)))).plus
    ((constant 32).times (p.plus (constant 2)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
