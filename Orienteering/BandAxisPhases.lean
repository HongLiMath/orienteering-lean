import Orienteering.BandAxisPrunePass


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




def entriesAt (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs ys : List V) :=
  charged (4*(I.vertices.length+1)) (offerStages I b fs j xs (ys.take I.vertices.length))

def entriesRate (n j : Nat) := 4*(n+1)+stageCost n j+4

theorem entries_at_le (w : ForestSize I b fs n) (hx : xs.length ≤ n) (j : Nat)
    (ys : List V) : Fits (entriesAt I b fs j xs ys) (entriesRate n j) :=
  charge_le (Nat.mul_le_mul_left 4 (Nat.succ_le_succ w.vertices))
    (stages_bound w.vertices w.links w.plan hx
      (Nat.le_trans (List.length_take_le ..) w.vertices) j)

def goToward (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) :=
  let a := pass I b fs s j xs b.H none
  charged a.work (entriesAt I b fs j xs a.out.2)

theorem toward_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) : (goToward I b fs s j xs).out = toward b I fs s xs := by
  simp only [goToward,entriesAt,charged,pass_eq,stages_out,toward]

def towardRate (n j : Nat) := passCost n j+entriesRate n j+4

theorem toward_le (w : ForestSize I b fs n) (hx : xs.length ≤ n) (s : State V) (j : Nat) :
    Fits (goToward I b fs s j xs) (towardRate n j) :=
  charge_le (pass_le w hx w.plan.paths s j none).2.2 (entries_at_le w hx j _)

def goPhases (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (v : V) :=
  let a := pass I b fs s j xs b.H (some v)
  charged a.work (joinRows (entriesAt I b fs j xs a.out.2) (goToward I b fs s j a.out.1))

theorem phases_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (v : V) :
    (goPhases I b fs s j xs v).out = phases b I fs s xs v := by
  simp only [goPhases,charged,joinRows,entriesAt,pass_eq,stages_out,toward_eq,phases,Virtual.middle]

def phasesRate (n j : Nat) := passCost n j+appendCost (entriesRate n j) (towardRate n j)+4

theorem phases_le (w : ForestSize I b fs n) (hx : xs.length ≤ n) (s : State V)
    (j : Nat) (v : V) : Fits (goPhases I b fs s j xs v) (phasesRate n j) := by
  have a := pass_le w hx w.plan.paths s j (some v)
  exact charge_le a.2.2 (join_le (entries_at_le w hx j _) (toward_le w a.1 s j))

theorem phases_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun N => phasesRate (f N) (g N)) ∧ Poly (fun N => towardRate (f N) (g N)) := by
  have a := (((constant 4).times (p.plus (constant 1))).plus (stages_poly p q)).plus (constant 4)
  have b := ((pass_poly p q).plus a).plus (constant 4)
  exact ⟨((pass_poly p q).plus (append_poly a b)).plus (constant 4),b⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
