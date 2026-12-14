import Orienteering.BandAxisMixStep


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


/-- The target may repeat an edge. We do not need a tree invariant
here. The number of current links plus the number of unprocessed
target links cannot increase. -/
def swapEdges (I : Instance V) (b : Completion.Plan V) (r : Growth.Record V)
    (flags : List (V → Bool)) (j : Nat) (xs : List V) (target f : Wood V) :
    Pairs V → Result (List (DP.Arc V))
  | [] => ⟨[],1⟩
  | (x,y)::es =>
    let u := insertLink I f target x y
    let a := charged u.work (mixedStep I b f u.out r flags j xs x y)
    joinRows a (swapEdges I b r flags j xs target u.out es)

theorem swap_edges_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r : Rat) (j : Nat) (xs : List V) (target f : Wood V) (es : Pairs V) :
    (swapEdges I b (Growth.run I A l) (Mix.masks I A b.H l r) j xs target f es).out =
      Mix.series I A b l r xs target f es := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp only [swapEdges,joinRows,charged,mixed_step_eq,ih,insert_link_eq,Mix.series]

def swapRate (n j : Nat) := chainRate n (insertRate n+stepRate n j+4)

theorem swap_edges_le (hi : I.vertices.length ≤ n) (cb : PlanSize b n)
    (target : f'.links.length ≤ n) (room : f₀.links.length+es.length ≤ n)
    (d : r₀.periods.length ≤ n) (num : flags.length ≤ n) (hx : xs.length ≤ n)
    (j : Nat) : Fits (swapEdges I b r₀ flags j xs f' f₀ es) (swapRate n j) := by
  apply chain_more (m := es.length) _ (Nat.le_trans (Nat.le_add_left ..) room)
  induction es generalizing f₀ with
  | nil =>
    simp only [swapEdges,List.length_nil,chainRate,Nat.zero_mul,Nat.zero_add]
    exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [List.length_cons] at room
    have spare : f₀.links.length+1 ≤ n := by omega
    have keep : (insertLink I f₀ f' x y).out.links.length ≤ f₀.links.length+1 := by
      rw [insert_link_eq]; exact Payload.insert_le ..
    rw [swapEdges,List.length_cons]
    exact chain_step (charge_le (insert_link_le hi (by omega) target x y)
      (mixed_step_le hi cb spare (Nat.le_trans keep spare) d num hx j x y))
      (ih (f₀ := (insertLink I f₀ f' x y).out) (by omega))

theorem swap_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => swapRate (f N) (g N) :=
  chain_rate_poly p (((insert_rate_poly p).plus (step_rate_poly p q)).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
