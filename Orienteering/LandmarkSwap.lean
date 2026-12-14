import Orienteering.LandmarkAdd

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}

variable {w : Rat} {f : Proposal V} {rows : V → List (Prune.Atom V)}
open Prune.Path (steps)

open Growth.Completion.Restricted
variable {anc anc' : List V} {φ : Pairs V → Rat}

variable {G J : Pairs V} {P : Prune.Region V → Prop} {α : Rat}

def swap (I : Instance V) (fs : List (Frame V)) (anc : List V) (ts : List (Trip V))
    (anc' : List V) (us : List (Trip V)) :=
  addTo I fs anc (arcs ts) anc' us ++
  [(arcs ts ++ arcs us, arcs us ++ arcs ts)] ++
  addTo I fs anc' (arcs us) anc ts

theorem swap_count (I : Instance V) (fs : List (Frame V)) (anc : List V) (ts : List (Trip V))
    (anc' : List V) (us : List (Trip V)) :
    (swap I fs anc ts anc' us).length ≤
    (arcs ts).length + ts.length + (arcs us).length + us.length + 3 := by
  have a := add_count I fs anc (arcs ts) anc' us
  have b := add_count I fs anc' (arcs us) anc ts
  simp only [swap,List.length_append,List.length_singleton]
  omega

omit [DecidableEq V] in
theorem min_profit (I : Instance V) (bs : List (Block V)) (H : Pairs V) :
    -total (metric I) H ≤ profit I bs H := by
  have p : earned bs [] ≤ earned bs H := earned_mono bs (by simp [touches])
  rw [zero_earned] at p
  rw [profit]
  grind

/-- While putting the second family in place we keep the first
one. After this the second family alone can pay for removing the first. -/
theorem swap_spec (hist : History I A lam fs s) (pin : A x)
    (ord : anc ⊆ anc' ∨ anc' ⊆ anc) (l : anc ⊆ pins) (r : anc' ⊆ pins)
    (fx : ∀ z ∈ pins, A z) (g : Rings Z anc ts) (h : Rings Z anc' us)
    (nn : 0 ≤ κ) (le : κ ≤ B)
    (shorter : total (metric I) (arcs ts) ≤ B)
    (each : ∀ q ∈ us, total (metric I) q.arcs ≤ κ)
    (start : τ+κ+κ ≤ Loops.saving I fs anc (arcs ts))
    (finish : τ+3*B ≤ Loops.saving I fs anc' (arcs us)) :
    Through (Step I A fs pins Z τ) (swap I fs anc ts anc' us) (arcs ts) (arcs us) := by
  have base := extra_paths I g (A := A) (fun z m => fx _ (l m))
  have stock := extra_paths I h (A := A) (fun z m => fx _ (r m))
  obtain ⟨p,c⟩ := add_spec hist pin ord l r fx base h nn each start (by
    have := second_gain hist anc anc' (arcs ts) (arcs us)
    grind)
  have d (q) (m : q ∈ ts) := Rat.le_trans (cost_part I m) shorter
  obtain ⟨w,v⟩ := add_spec hist pin ord.symm r l fx stock g (Rat.le_trans nn le) d (τ := τ)
    (by grind) (by
      have := min_profit I (unpaid fs anc' (arcs us) anc) (arcs ts)
      grind)
  have mid : Through (Step I A fs pins Z τ) [(arcs ts ++ arcs us,arcs us ++ arcs ts)]
      (arcs ts ++ arcs us) (arcs us ++ arcs ts) := by
    refine .step (.head _) ⟨0,Rat.le_refl,Edit.same I pin Rat.le_refl List.perm_append_comm,?_,?_⟩
    · simpa only [Rat.add_zero] using c
    simpa only [Rat.add_zero] using v
  exact (p.append mid).append w.rev

end Orienteering.Discount.Landmark
