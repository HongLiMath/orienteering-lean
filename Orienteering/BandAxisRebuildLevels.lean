import Orienteering.BandAxisLayers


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


def rebuildLevels (I : Instance V) (f : Wood V) (r : Growth.Record V) (j : Nat) :=
  let a := schedules f j r
  let z := collect (labelPrefix I a.out) (List.range (a.out.length+1))
  charged (a.work+6*(a.out.length+2)) z

theorem rebuild_levels_eq (I : Instance V) (f : Wood V) (r : Growth.Record V) (j : Nat) :
    (rebuildLevels I f r j).out = Wood.layerList I (Wood.through f r.periods r.last) := by
  simp only [rebuildLevels,charged,collect_out,schedule_eq,label_prefix_eq,Wood.layerList]

def levelsRate (n j : Nat) :=
  let a := scheduleRate n j
  a+6*(a+2)+repeated (a+1) (labelRate (n+a))+4

theorem rebuild_levels_le (hi : I.vertices.length ≤ n) (hf : f₀.links.length ≤ n)
    (d : r₀.periods.length ≤ n) (j : Nat) :
    Fits (rebuildLevels I f₀ r₀ j) (levelsRate n j) := by
  have a := schedule_le hf d j
  have h := Nat.le_trans hi (Nat.le_add_right n (scheduleRate n j))
  have k := Nat.le_trans a.size (Nat.le_add_left _ n)
  unfold rebuildLevels levelsRate
  refine charge_le (Nat.add_le_add a.work (Nat.mul_le_mul_left 6 (Nat.add_le_add_right a.size _))) ?_
  exact fits_collect (by rw [List.length_range]; exact Nat.succ_le_succ a.size)
    (fun z _ => label_prefix_le h k z)

theorem levels_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => levelsRate (f N) (g N) :=
  let a := schedule_poly p q
  let b := a.plus ((constant 6).times (a.plus (constant 2)))
  (b.plus (repeated_poly (a.plus (constant 1)) (label_poly (p.plus a)))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
