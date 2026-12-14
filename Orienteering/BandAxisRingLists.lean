import Orienteering.BandAxisInterleave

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


def loadPool (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lam : Rat) (j : Nat) :=
  let w := closeRings I A lam cfg.g cfg.base cfg.small j
  (⟨[] :: w.out,w.work+2⟩ : Result _)

def loadBank (I : Instance V) (A : V → Bool) (cfg : Scheme V) (l r : Rat) (j : Nat) :=
  let f := fun s => closeRings I A s cfg.g cfg.base cfg.large j
  let a := f l
  let b := f r
  (⟨a.out++b.out,a.work+b.work+4*(a.out.length+1)⟩ : Result _)

theorem load_pool (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lam : Rat) (j : Nat) :
    (loadPool I A cfg lam j).out = Loops.pool I A cfg lam := by
  simp only [loadPool,close_eq,Loops.pool]

theorem load_bank (I : Instance V) (A : V → Bool) (cfg : Scheme V) (l r : Rat) (j : Nat) :
    (loadBank I A cfg l r j).out = Loops.bank I A cfg l r := by
  simp only [loadBank,close_eq,Loops.bank]

def poolRate (N j K : Nat) := closeCost N j K+2+((Reserve.choices N)^K+1)

def bankRate (N j K : Nat) :=
  closeCost N j K+closeCost N j K+4*((Reserve.choices N)^K+1)

theorem pool_le (I : Instance V) (A : V → Bool) (cfg : Scheme V) (pos : 0 ≤ l) (j : Nat) :
    Fits (loadPool I A cfg l j) (poolRate I.vertices.length j cfg.small) := by
  refine ⟨Nat.le_trans (Nat.add_le_add_right (close_le I A pos cfg.g cfg.base cfg.small j) _)
    (Nat.le_add_right ..),?_⟩
  rw [load_pool,Loops.pool,List.length_cons]
  exact Nat.le_trans (Nat.add_le_add_right (Loops.catalog_size I A pos _ _ _) 1) (Nat.le_add_left ..)

theorem bank_le (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (j : Nat) : Fits (loadBank I A cfg l r j) (bankRate I.vertices.length j cfg.large) := by
  have x := Loops.catalog_size I A lo cfg.g cfg.base cfg.large
  have y := Loops.catalog_size I A hi cfg.g cfg.base cfg.large
  simp only [loadBank,close_eq]
  refine ⟨Nat.add_le_add (Nat.add_le_add (close_le I A lo _ _ _ _) (close_le I A hi _ _ _ _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right x 1)),?_⟩
  rw [List.length_append]
  unfold bankRate
  omega

theorem pool_poly {f : Nat → Nat} (p : Poly f) (K : Nat) :
    Poly fun N => poolRate N (f N) K :=
  ((close_poly p K).plus (constant 2)).plus ((Reserve.fixed_power K).plus (constant 1))

theorem bank_poly {f : Nat → Nat} (p : Poly f) (K : Nat) :
    Poly fun N => bankRate N (f N) K :=
  ((close_poly p K).plus (close_poly p K)).plus
    ((constant 4).times ((Reserve.fixed_power K).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
