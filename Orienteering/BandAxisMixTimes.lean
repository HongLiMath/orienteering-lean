import Orienteering.BandAxisMixSeries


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


def successive (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (flags : List (V → Bool)) (j : Nat) (xs : List V) (η : Rat) :
    Nat → Result (List (DP.Arc V))
  | 0 => ⟨[],1⟩
  | k+1 =>
    let a := snapshot I b f g η (k+1)
    let c := snapshot I b f g η k
    let z := swapEdges I b f flags j xs c.out a.out c.out.links
    joinRows (charged (a.work+c.work+8) z) (successive I b f g flags j xs η k)

theorem successive_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j : Nat) (xs : List V) (m : Nat) :
    (successive I b (Growth.run I A l) (Growth.run I A r)
      (Mix.masks I A b.H l r) j xs η m).out = Mix.walk I A b l r η xs m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [successive,joinRows,charged,ih,swap_edges_eq,snapshot_eq,Mix.walk]

def timeRate (n j m : Nat) :=
  chainRate m (snapshotRate n+snapshotRate n+8+swapRate (n+n) j+4)

theorem successive_le (hi : I.vertices.length ≤ n) (cb : PlanSize b n)
    (room : b.H.length+r₀.periods.length+s₀.periods.length ≤ n)
    (num : flags.length ≤ n) (hx : xs.length ≤ n) (j : Nat) (η : Rat) (m : Nat) :
    Fits (successive I b r₀ s₀ flags j xs η m) (timeRate n j m) := by
  have le : n ≤ n+n := Nat.le_add_right ..
  have d : r₀.periods.length ≤ n+n := by omega
  induction m with
  | zero =>
    simp only [successive,timeRate,chainRate,Nat.zero_mul,Nat.zero_add]
    exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | succ k ih =>
    have a := snapshot_le hi room η (k+1)
    have c := snapshot_le hi room η k
    have z := swap_edges_le (es := (snapshot I b r₀ s₀ η k).out.links)
      (Nat.le_trans hi le) (cb.lift le) (Nat.le_trans c.2 le) (Nat.add_le_add a.2 c.2)
      d (Nat.le_trans num le) (Nat.le_trans hx le) j
    rw [successive]
    exact chain_step (charge_le (Nat.add_le_add_right (Nat.add_le_add a.1 c.1) 8) z) ih

theorem time_rate_poly {f g u : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly u) :
    Poly fun N => timeRate (f N) (g N) (u N) :=
  let a := snapshot_poly p
  let b := (a.plus a).plus (constant 8)
  chain_rate_poly r ((b.plus (swap_rate_poly (p.plus p) q)).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
