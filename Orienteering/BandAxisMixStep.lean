import Orienteering.BandAxisExchangeRows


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


def prunedScore (I : Instance V) (f : Wood V) (flags : List (V → Bool)) (j : Nat) (xs : List V) :=
  let a := treePass I f [] flags j xs
  (⟨value I a.out.1,a.work+(I.vertices.length+1)*(4*a.out.1.length+9)⟩ : Result Rat)

theorem pruned_score_eq (I : Instance V) (f : Wood V) (flags : List (V → Bool))
    (j : Nat) (xs : List V) :
    (prunedScore I f flags j xs).out = Wood.localScore I f flags xs := by
  simp only [prunedScore,tree_pass_eq,Wood.localScore]

def scoreRate (n j : Nat) := treePassRate n j+(n+1)*(4*n+9)

theorem pruned_score_le (hi : I.vertices.length ≤ n) (hf : f₀.links.length ≤ n)
    (num : flags.length ≤ n) (hx : xs.length ≤ n) (j : Nat) :
    (prunedScore I f₀ flags j xs).work ≤ scoreRate n j := by
  have a : Sizes I f₀ [] flags n := ⟨hi,hf,Nat.zero_le _,num⟩
  have w := tree_pass_le a hx j
  exact Nat.add_le_add w.2.2 (Nat.mul_le_mul (Nat.succ_le_succ hi)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ w.1) _))

def mixedStep (I : Instance V) (b : Completion.Plan V) (f g : Wood V) (r : Growth.Record V)
    (flags : List (V → Bool)) (j : Nat) (xs : List V) (x y : V) :=
  let p := prunedScore I f flags j xs
  let q := prunedScore I g flags j xs
  let w := p.work+q.work+5
  if p.out < q.out then
    let a := rebuildLevels I f r j
    charged (w+a.work) (exchanged I b f a.out flags j xs x y)
  else ⟨[],w⟩

theorem mixed_step_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (f g : Wood V) (l r : Rat) (j : Nat) (xs : List V) (x y : V) :
    (mixedStep I b f g (Growth.run I A l) (Mix.masks I A b.H l r) j xs x y).out =
      Mix.oneStep I A b l r xs f g x y := by
  simp only [mixedStep,pruned_score_eq,Mix.oneStep,Mix.score,Mix.levels]
  split
  · simp only [charged,exchanged_eq,rebuild_levels_eq]
  rfl

omit [DecidableEq V] in
theorem PlanSize.lift (cb : PlanSize b n) (h : n ≤ m) :
    PlanSize b m :=
  ⟨Nat.le_trans cb.paths h,Nat.le_trans cb.gaps h,Nat.le_trans cb.rounds h⟩

def stepRate (n j : Nat) :=
  scoreRate n j+scoreRate n j+5+levelsRate n j+exchangeRate (n+levelsRate n j) j+4

theorem mixed_step_le (hi : I.vertices.length ≤ n) (cb : PlanSize b n)
    (hf : f₀.links.length+1 ≤ n) (hg : f'.links.length ≤ n)
    (d : r₀.periods.length ≤ n) (num : flags.length ≤ n) (hx : xs.length ≤ n)
    (j : Nat) (x y : V) : Fits (mixedStep I b f₀ f' r₀ flags j xs x y) (stepRate n j) := by
  have h : f₀.links.length ≤ n := Nat.le_trans (Nat.le_add_right ..) hf
  have a := Nat.add_le_add_right (Nat.add_le_add (pruned_score_le hi h num hx j)
    (pruned_score_le hi hg num hx j)) 5
  have z := rebuild_levels_le hi h d j
  have le := Nat.le_add_right n (levelsRate n j)
  have u : Sizes I f₀ (rebuildLevels I f₀ r₀ j).out flags (n+levelsRate n j) :=
    ⟨Nat.le_trans hi le,Nat.le_trans h le,Nat.le_trans z.size (Nat.le_add_left ..),Nat.le_trans num le⟩
  unfold mixedStep
  dsimp only
  split
  · exact charge_le (Nat.add_le_add a z.work)
      (exchanged_le u (cb.lift le) (Nat.le_trans hx le) (Nat.le_trans hf le) j x y)
  exact ⟨Nat.le_trans a (by unfold stepRate; omega),Nat.zero_le _⟩

theorem step_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => stepRate (f N) (g N) :=
  let x := (tree_pass_poly p q).plus
    ((p.plus (constant 1)).times (((constant 4).times p).plus (constant 9)))
  let t := levels_poly p q
  ((((x.plus x).plus (constant 5)).plus t).plus (exchange_poly (p.plus t) q)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
