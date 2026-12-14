import Orienteering.BandAxisChangeOffers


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




def plainOffer (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) :=
  let a := pass I b fs s j xs b.H none
  let z := offerSet I b fs j a.out.1
  (⟨z.out,a.work+z.work+4⟩ : Result _)

def ordinaryOffers (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l : Rat) (j : Nat) :=
  let z := Meter.evaluate I A l
  let d := listBlocks I z.out.periods z.out.last j
  charged (z.work+d.work) (Meter.walk (plainOffer I b z.out.periods z.out.last j) d.out)

theorem ordinary_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l : Rat) (j : Nat) :
    (ordinaryOffers I A b l j).out = Series.ordinaryList I A b l := by
  simp only [ordinaryOffers,charged,walk_out,list_blocks_eq,plainOffer,pass_eq,offer_set_eq,
    Meter.evaluate_eq,List.map_map,Series.ordinaryList,Series.plain,Restricted.clip]
  rfl

def ordinaryCost (N n j : Nat) :=
  Meter.limit N+blockRate n j+counted n (passCost n j+setCost n j+4)+4

theorem ordinary_le (lo : 0 ≤ l) (w : ForestSize I b (Growth.run I A l).periods n) (j : Nat) :
    Fits (ordinaryOffers I A b l j) (ordinaryCost I.vertices.length n j) := by
  have a := list_blocks_le w (Growth.run I A l).last j
  simp only [ordinaryOffers,Meter.evaluate_eq]
  refine charge_le (Nat.add_le_add (Meter.evaluate_bound I A lo) a.1)
    (mapped a.2.1 (fun xs hx => ?_))
  have d := pass_le w (a.2.2 xs hx) w.plan.paths (Growth.run I A l).last j none
  exact Nat.add_le_add_right (Nat.add_le_add d.2.2
    (offer_set_le w.vertices w.links w.plan d.1 j)) _

theorem ordinary_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => ordinaryCost N (f N) (g N) :=
  let a := ((pass_poly p q).plus (set_poly p q)).plus (constant 4)
  ((Meter.limit_poly.plus (blocks_rate_poly p q)).plus (counted_poly p a)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
