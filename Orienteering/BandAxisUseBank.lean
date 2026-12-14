import Orienteering.BandAxisUsePool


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


def addReserve (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j m : Nat) (v : Motion V) (rs : List (Trip V)) :=
  let a := augSteps rs v.steps
  charged a.work (makeMenu I A b l r η j m a.out v.last)

theorem add_reserve_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j m : Nat) (v : Motion V) (rs : List (Trip V)) :
    (addReserve I A b l r η j m v rs).out =
      Loops.options I A b l r η m rs v.steps v.last := by
  simp only [addReserve,charged,aug_eq,menu_eq,Loops.options]

def reserveRate (N h k j m K : Nat) :=
  let a := ringEdges N K
  let z := repeated k (handCost k a K)
  z+menuRate N h (k+a) z j m+4

theorem add_reserve_le (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (cb : PlanSize b h) (sz : SmallMotion u₁ k) (mem : rs ∈ Loops.bank I A cfg l r)
    (η : Rat) (j m : Nat) :
    Fits (addReserve I A b l r η j m u₁ rs) (reserveRate I.vertices.length h k j m cfg.large) := by
  have p := bank_length mem
  have a := aug_le sz.paths sz.steps p.2 (Nat.le_of_eq p.1)
  have d : Payload.Bounded (augSteps rs u₁.steps).out
      (k+ringEdges I.vertices.length cfg.large) := by
    rw [aug_eq]
    exact Payload.mono (Payload.augmented rs sz.paths) (Nat.add_le_add_left p.2 k)
  exact charge_le a.work (menu_le I A lo hi cb a.size d
    (Nat.le_trans sz.last (Nat.le_add_right ..)) η j m)

theorem reserve_rate_poly {a b c d : Nat → Nat} (p : Poly a) (q : Poly b)
    (r : Poly c) (s : Poly d) (K : Nat) :
    Poly fun N => reserveRate N (a N) (b N) (c N) (d N) K :=
  let v := ring_edges_poly K
  let z := repeated_poly q (hand_poly q v K)
  (z.plus (menu_rate_poly p (q.plus v) z r s)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
