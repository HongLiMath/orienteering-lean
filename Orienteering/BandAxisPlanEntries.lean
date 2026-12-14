import Orienteering.BandAxisPlanOffer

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


def charged {Y : Type} (pre : Nat) (z : Result (List Y)) :=
  (⟨z.out,pre+z.work+4⟩ : Result _)

theorem charge_le {Y : Type} {z : Result (List Y)} {t : Nat}
    (b : t ≤ n) (u : Fits z k) : Fits (charged t z) (n+k+4) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add b u.work) _,
    Nat.le_trans u.size (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))⟩

def offerSet (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (j : Nat)
    (xs : List V) :=
  let a := actual I b.H fs xs
  let z := offerWalk I b j xs a.out
  (⟨z.out,a.work+z.work+4⟩ : Result _)

theorem offer_set_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs : List V) : (offerSet I b fs j xs).out = b.entry I fs xs := by
  simp only [offerSet,offer_eq,actual_eq,Plan.entry]

def setCost (n j : Nat) := actualCost n+offerCost n j+4

theorem offer_set_le (hi : I.vertices.length ≤ n) (paths : b.H.length+fs.length ≤ n)
    (cb : PlanSize b n) (hx : xs.length ≤ n) (j : Nat) :
    (offerSet I b fs j xs).work ≤ setCost n j :=
  Nat.add_le_add_right (Nat.add_le_add (actual_le hi paths hx)
    (offer_le hi (by rw [actual_eq]; exact Nat.le_trans (real_bound ..) paths) cb hx j)) _

def offerStages (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs ys : List V) :=
  let a := Wood.Measure.stages xs ys
  charged a.work (Meter.walk (fun z : List V × V => offerSet I b fs j z.1) a.out)

theorem stages_out (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (j : Nat) (xs ys : List V) :
    (offerStages I b fs j xs ys).out = b.entries I fs xs ys := by
  simp only [offerStages,charged,Wood.Measure.stages_eq,walk_out,offer_set_eq,Plan.entries]

def stageCost (n j : Nat) := n*(spanWork n 2+6)+1 + counted n (setCost n j)+4

theorem stages_bound (hi : I.vertices.length ≤ n) (paths : b.H.length+fs.length ≤ n)
    (cb : PlanSize b n) (hx : xs.length ≤ n) (hy : ys.length ≤ n) (j : Nat) :
    Fits (offerStages I b fs j xs ys) (stageCost n j) := by
  refine charge_le (Nat.le_trans (Wood.Measure.stages_le hx ys)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hy) _)) ?_
  rw [Wood.Measure.stages_eq]
  refine mapped (by rw [Wood.views_size]; exact hy) (fun z m => offer_set_le hi paths cb ?_ j)
  exact Nat.le_trans (Carve.Band.Boundary.Whole.Sweep.Metered.view_sizes xs ys z m) hx

theorem set_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => setCost (f N) (g N) :=
  let u := (complete_poly p).plus (span_poly p (((constant 10).times p).plus (constant 14)))
  (u.plus (offer_poly p q)).plus (constant 4)

theorem stages_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => stageCost (f N) (g N) :=
  let u := (p.times ((span_poly p (constant 2)).plus (constant 6))).plus (constant 1)
  (u.plus (counted_poly p (set_poly p q))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
