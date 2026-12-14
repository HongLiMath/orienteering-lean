import Orienteering.BandAxisPatchSlots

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


def patched (I : Instance V) (b : Completion.Plan V) (j : Nat) (es : Pairs V) :=
  let a := Recovery.expand I b.allowed j b.n es
  let c := fixSlots I a.out b.gaps
  let t := Recovery.tour b.x b.y (b.H ++ es ++ c.out)
  (⟨t.out,a.work+c.work+t.work+12*(b.H.length+es.length+1)⟩ : Result _)

theorem patched_eq (I : Instance V) (b : Completion.Plan V) (j : Nat) (es : Pairs V) :
    (patched I b j es).out = b.path I es := by
  simp only [patched,Recovery.tour_eq,slots_eq,Recovery.expand_eq,
    Plan.path,Gap.walk,Gap.corrected]

def patchRoom (n : Nat) := n+n*(n+1)
def tourRoom (n : Nat) := n+n+(patchRoom n+2*n)
def patchCost (n j : Nat) :=
  n*expandCost n j+1+(n*patchRate (patchRoom n)+1)+tourCost (tourRoom n)+12*(n+n+1)

structure PlanSize (b : Completion.Plan V) (n : Nat) : Prop where
  paths : b.H.length ≤ n
  gaps : b.gaps.length ≤ n
  rounds : b.n ≤ n

theorem patched_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (cb : PlanSize b n) (j : Nat) :
    (patched I b j es).work ≤ patchCost n j ∧
      (patched I b j es).out.length ≤ 2*tourRoom n := by
  let a := Recovery.expand I b.allowed j b.n es
  have w := Nat.le_trans (Recovery.expand_le hi cb.rounds j b.allowed es)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  have bound : a.out.length ≤ patchRoom n := by
    unfold a; rw [Recovery.expand_eq]
    exact Nat.le_trans (Gap.expand_size ..) (Nat.le_trans (Nat.mul_le_mul len
      (Nat.succ_le_succ cb.rounds)) (Nat.le_add_left ..))
  have u := Nat.le_trans (slots_le (Nat.le_trans hi (show n ≤ patchRoom n from Nat.le_add_right ..))
    bound b.gaps) (Nat.add_le_add_right (Nat.mul_le_mul_right _ cb.gaps) _)
  have t : (b.H ++ es ++ (fixSlots I a.out b.gaps).out).length ≤ tourRoom n := by
    rw [List.length_append,List.length_append,slots_eq]
    exact Nat.add_le_add (Nat.add_le_add cb.paths len) (Nat.le_trans (Gap.repair_size ..)
      (Nat.add_le_add bound (Nat.mul_le_mul_left _ cb.gaps)))
  refine ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w u) (Recovery.tour_le b.x b.y t))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add cb.paths len))),?_⟩
  simp only [patched,Recovery.tour_eq]
  exact Nat.le_trans (Euler.walk_size ..).1 (Nat.mul_le_mul_left _ t)

theorem patched_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun N => patchCost (f N) (g N)) ∧ Poly (fun N => tourRoom (f N)) := by
  have a := p.plus (p.times (p.plus (constant 1)))
  have b := (p.plus p).plus (a.plus ((constant 2).times p))
  have c := ((solve_poly p q).plus ((constant 4).times (p.plus (constant 1)))).plus (constant 6)
  have d := (p.times c).plus (constant 1)
  have e := (p.times (patch_poly a)).plus (constant 1)
  exact ⟨((d.plus e).plus (tour_poly b)).plus
    ((constant 12).times ((p.plus p).plus (constant 1))),b⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
