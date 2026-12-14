import Orienteering.BandAxisExchangeOrder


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


def mixedOffer (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs : List V) :=
  let p := Wood.Measure.build I ⟨[],[]⟩ b.H
  let q := selectAll (Recovery.accept p.out xs) f.links
  let z := offerWalk I b j xs q.out
  (⟨z.out,p.work+q.work+z.work+5⟩ : Result _)

theorem mixed_offer_eq (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs : List V) :
    (mixedOffer I b f j xs).out = b.offer I xs (Mix.paid I b.H f xs) := by
  have eq : (Wood.Measure.build I ⟨[],[]⟩ b.H).out.wood = seed I b.H :=
    Wood.Measure.build_eq I ⟨[],[]⟩ b.H
  simp only [mixedOffer,offer_eq,select_out,accept_eq,eq,Mix.paid]

def mixedOfferCost (n j : Nat) := linkRate n+spanWork n (10*n+14)+offerCost n j+5

theorem mixed_offer_le (hi : I.vertices.length ≤ n) (cb : PlanSize b n)
    (hf : f₀.links.length ≤ n) (hx : xs.length ≤ n) (j : Nat) :
    (mixedOffer I b f₀ j xs).work ≤ mixedOfferCost n j := by
  have p := Wood.Measure.build_le I ⟨[],[]⟩ b.H hi (Nat.zero_le _)
  have k := Nat.le_trans p.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ cb.paths) _)
  have q := select_work hf (accept_le p.1 hx)
  unfold mixedOffer mixedOfferCost
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.le_trans k ?_) q)
    (offer_le hi ?_ cb hx j)) _
  · unfold linkRate; omega
  · rw [select_out]; exact Nat.le_trans (List.length_filter_le ..) hf

def mixedRows (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs ys : List V) :=
  let a := Wood.Measure.stages xs ys
  charged a.work (Meter.walk (fun z : List V × V => mixedOffer I b f j z.1) a.out)

theorem mixed_rows_eq (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (j : Nat) (xs ys : List V) :
    (mixedRows I b f j xs ys).out = Mix.entries I b f xs ys := by
  simp only [mixedRows,charged,Wood.Measure.stages_eq,walk_out,mixed_offer_eq,Mix.entries]

def mixedRowsCost (n j : Nat) :=
  (n+n)*(spanWork n 2+6)+1+counted (n+n) (mixedOfferCost n j)+4

theorem mixed_rows_le (hi : I.vertices.length ≤ n) (cb : PlanSize b n) (hf : f₀.links.length ≤ n)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n+n) (j : Nat) :
    Fits (mixedRows I b f₀ j xs ys) (mixedRowsCost n j) := by
  refine charge_le (Nat.le_trans (Wood.Measure.stages_le hx ys)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hy) _)) ?_
  rw [Wood.Measure.stages_eq]
  refine mapped (by rw [Wood.views_size]; exact hy) (fun z m => mixed_offer_le hi cb hf ?_ j)
  exact Nat.le_trans (Carve.Band.Boundary.Whole.Sweep.Metered.view_sizes xs ys z m) hx

theorem mixed_rows_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => mixedRowsCost (f N) (g N) :=
  let a := (link_poly p).plus (span_poly p (((constant 10).times p).plus (constant 14)))
  let c := (a.plus (offer_poly p q)).plus (constant 5)
  let u := ((p.plus p).times ((span_poly p (constant 2)).plus (constant 6))).plus (constant 1)
  (u.plus (counted_poly (p.plus p) c)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
