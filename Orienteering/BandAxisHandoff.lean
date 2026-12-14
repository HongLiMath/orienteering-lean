import Orienteering.BandAxisComposeRings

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


def handOver (rs : List (Trip V)) (p : Pairs V × Pairs V) :=
  let v := composeOrders p.2 rs
  let z := arcs rs
  let out := p :: (p.1++z,p.2++z) :: v.out
  (⟨out,v.work+12*(p.1.length+p.2.length+weight rs+1)⟩ : Result _)

def handCost (k h K : Nat) :=
  composeCost (k+h) K+12*(k+k+(h+2*K)+1)

omit [DecidableEq V] in
theorem hand_le (l₁ : es.length ≤ k) (l₂ : qs.length ≤ k)
    (len : (arcs rs).length ≤ h) (sz : rs.length ≤ K) :
    Fits (handOver rs (es,qs)) (handCost k h K) := by
  have w := compose_le (Nat.add_le_add l₂ len) sz
  refine ⟨Nat.add_le_add w.work (Nat.mul_le_mul_left _ ?_),?_⟩
  · unfold weight; dsimp; omega
  · have a := w.size
    simp only [handOver,List.length_cons,handCost]
    omega

def augSteps (rs : List (Trip V)) (ms : Moves V) := collect (handOver rs) ms

omit [DecidableEq V] in
theorem aug_eq (rs : List (Trip V)) (ms : Moves V) :
    (augSteps rs ms).out = Loops.augment rs ms := by
  simp only [augSteps,collect_out,handOver,compose_eq,Loops.augment,Loops.handoff]

omit [DecidableEq V] in
theorem aug_le (paths : Payload.Bounded ms k) (steps : ms.length ≤ m)
    (len : (arcs rs).length ≤ h) (sz : rs.length ≤ K) :
    Fits (augSteps rs ms) (repeated m (handCost k h K)) :=
  fits_collect steps (fun _ mem => hand_le (paths _ mem).1 (paths _ mem).2 len sz)

theorem hand_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) (K : Nat) :
    Poly fun N => handCost (f N) (g N) K :=
  (compose_poly (p.plus q) K).plus ((constant 12).times
    (((p.plus p).plus (q.plus (constant (2*K)))).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
