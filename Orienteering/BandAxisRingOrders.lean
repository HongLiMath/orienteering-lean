import Orienteering.BandAxisInsertRings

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


def placements : List (Trip V) → Result (List (List (Trip V)))
  | [] => ⟨[[]],2⟩
  | r::rs =>
    let t := placements rs
    let u := collect (fun s : List (Trip V) => ⟨[r::s,s++[r]],4*(s.length+2)⟩) t.out
    ⟨u.out,t.work+u.work+3⟩

omit [DecidableEq V] in
theorem placements_eq (ts : List (Trip V)) : (placements ts).out = orders ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [placements,ih,collect_out,orders]

def orderStep (K : Nat) := repeated (2^K) (4*(K+2))+3

omit [DecidableEq V] in
theorem placements_le (sz : ts.length ≤ K) :
    (placements ts).work ≤ 2+ts.length*orderStep K := by
  induction ts with
  | nil => simp [placements]
  | cons t ts ih =>
    rw [List.length_cons] at sz
    have sub : ts.length ≤ K := by omega
    specialize ih sub
    have num : (orders ts).length ≤ 2^K :=
      Nat.le_trans (orders_size ts) (Nat.pow_le_pow_right (by decide) sub)
    let f := fun s : List (Trip V) => (⟨[t::s,s++[t]],4*(s.length+2)⟩ : Result _)
    have u : Fits (collect f (orders ts)) (repeated (2^K) (4*(K+2))) := by
      apply fits_collect num
      intro s m
      have le := Nat.le_trans (Nat.le_of_eq (Loops.ordered m).length_eq) sub
      refine ⟨Nat.mul_le_mul_left 4 (Nat.add_le_add_right le 2),?_⟩
      simp only [f,List.length_cons,List.length_nil]; omega
    rw [placements,List.length_cons,Nat.succ_mul ts.length]
    simp only [placements_eq]
    have le := u.work
    unfold f at le
    unfold orderStep at ih ⊢
    omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
