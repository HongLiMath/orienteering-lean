import Orienteering.BandAxisReturnAcross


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


/-- The left record is shared by all interpolation times. Include all
zero-duration events at the cutoff, exactly as in initialPart. -/
def timed (t : Rat) : List (Frame V) → Result (List (Frame V))
  | [] => ⟨[],1⟩
  | f::fs =>
    if f.move.1 ≤ t then
      let a := timed (t-f.move.1) fs
      ⟨f::a.out,a.work+6⟩
    else ⟨[],4⟩

theorem timed_eq (I : Instance V) (s : State V) (t : Rat) (k : Nat) :
    (timed t (simulate I s k).periods).out = initialPart I s t k := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    rw [simulate,initialPart]
    cases h : next I s with
    | none => rfl
    | some o => by_cases ht : o.1 ≤ t <;> simp [timed,ht,ih]

omit [DecidableEq V] in
theorem timed_le (fs : List (Frame V)) (t : Rat) :
    (timed t fs).out.length ≤ fs.length ∧ (timed t fs).work ≤ 6*fs.length+1 := by
  induction fs generalizing t with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons f fs ih =>
    specialize ih (t-f.move.1)
    rw [timed,List.length_cons]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

def snapshot (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (η : Rat) (k : Nat) :=
  let a := timed ((k:Rat)*η) f.periods
  let w := Wood.Measure.complete I b.H (a.out++g.periods)
  (⟨w.out,a.work+w.work+6*(a.out.length+1)⟩ : Result _)

theorem snapshot_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l r η : Rat)
    (k : Nat) :
    (snapshot I b (Growth.run I A l) (Growth.run I A r) η k).out = Mix.atTime I A b l r η k := by
  simp only [snapshot,Wood.Measure.complete_eq,Mix.atTime,Mix.spliceTree,
    Param.frames,Growth.run,timed_eq]

def snapshotRate (n : Nat) := 6*n+1+completeCost n+6*(n+1)

theorem snapshot_le (hi : I.vertices.length ≤ n)
    (sum : b.H.length+r₀.periods.length+s₀.periods.length ≤ n) (η : Rat) (k : Nat) :
    let a := snapshot I b r₀ s₀ η k
    a.work ≤ snapshotRate n ∧ a.out.links.length ≤ n := by
  let fs := (timed ((k:Rat)*η) r₀.periods).out
  have u := timed_le r₀.periods ((k:Rat)*η)
  have a : fs.length ≤ r₀.periods.length := u.1
  have z : (fs++s₀.periods).length ≤ n := by rw [List.length_append]; omega
  have cost := Nat.le_trans u.2
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (show r₀.periods.length ≤ n by omega)) _)
  refine ⟨Nat.add_le_add (Nat.add_le_add cost (Wood.Measure.complete_le hi z
    (show b.H.length ≤ n by omega))) (Nat.mul_le_mul_left 6
      (show fs.length+1 ≤ n+1 by omega)),?_⟩
  simp only [snapshot,Wood.Measure.complete_eq]
  have p := Wood.scan_length I (Wood.empty V) b.H
  change (seed I b.H).links.length ≤ 0+b.H.length at p
  have q : (Growth.links (fs++s₀.periods)).length ≤ fs.length+s₀.periods.length :=
    Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (List.length_append))
  exact Nat.le_trans (Wood.scan_length I (seed I b.H) (Growth.links (fs++s₀.periods))) (by omega)

theorem snapshot_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => snapshotRate (f N) :=
  ((((constant 6).times p).plus (constant 1)).plus (complete_poly p)).plus
    ((constant 6).times (p.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
