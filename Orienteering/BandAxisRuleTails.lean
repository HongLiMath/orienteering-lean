import Orienteering.BandAxisReturnOne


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




/-- Only the first list is copied. This linear recurrence is also used
when we pass from one pair of forests to the next. -/
def chainRate (m k : Nat) := m*(k+3*k+5)+1

theorem Fits.expand {a : Result (List F)} (w : Fits a k) (le : k ≤ n) : Fits a n :=
  ⟨Nat.le_trans w.work le,Nat.le_trans w.size le⟩

theorem chain_step {a d : Result (List F)} (w : Fits a k) (t : Fits d (chainRate m k)) :
    Fits (joinRows a d) (chainRate (m+1) k) := by
  refine (join_le w t).expand ?_
  unfold chainRate appendCost
  rw [Nat.succ_mul m]
  omega

theorem chain_more {a : Result (List F)} (w : Fits a (chainRate m k)) (h : m ≤ n) :
    Fits a (chainRate n k) :=
  w.expand (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

theorem chain_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => chainRate (f N) (g N) :=
  (p.times ((q.plus ((constant 3).times q)).plus (constant 5))).plus (constant 1)

def releaseAll (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) : List (V → Bool) → Result (List (DP.Arc V))
  | [] => ⟨[],1⟩
  | p::ps =>
    joinRows (releaseOne I b fs s j xs (p::ps) p) (releaseAll I b fs s j xs ps)

theorem release_all_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) :
    (releaseAll I b fs s j xs flags).out = Return.release I b fs s xs flags := by
  induction flags with
  | nil => rfl
  | cons p ps ih => simp only [releaseAll,joinRows,release_one_eq,ih,Return.release]

theorem release_all_le (w : ForestSize I b fs n) (hx : xs.length ≤ n)
    (num : fs.length+flags.length ≤ n) (s : State V) (j : Nat) :
    Fits (releaseAll I b fs s j xs flags) (chainRate n (oneRate n j)) := by
  apply chain_more (m := flags.length) _ (Nat.le_trans (Nat.le_add_left ..) num)
  induction flags with
  | nil =>
    simp only [releaseAll,List.length_nil,chainRate,Nat.zero_mul,Nat.zero_add]
    exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | cons p ps ih =>
    rw [releaseAll,List.length_cons]
    exact chain_step (release_one_le w hx num s j p)
      (ih (by rw [List.length_cons] at num; omega))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
