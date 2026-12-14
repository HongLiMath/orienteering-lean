import Orienteering.LandmarkMove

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

/-- Use the same order for all quotas. The last move permutes the
arcs back to a specified order, so two such sequences can be joined. -/
def addTo (I : Instance V) (fs : List (Frame V)) (anc : List V) (H : Pairs V)
    (anc' : List V) (ts : List (Trip V)) :=
  let us := arrange I (unpaid fs anc H anc') [] ts
  Loops.put H us ++ [(H ++ arcs us,H ++ arcs ts)]

omit [DecidableEq V] in
theorem perm_rings (ts' : List (Trip V)) (h : ts'.Perm ts) (g : Rings Z pins ts) :
    Rings Z pins ts' := fun q m => g q (h.mem_iff.mp m)

theorem add_count (I : Instance V) (fs : List (Frame V)) (anc : List V) (H : Pairs V)
    (anc' : List V) (ts : List (Trip V)) :
    (addTo I fs anc H anc' ts).length ≤ (arcs ts).length + ts.length + 1 := by
  let bs := unpaid fs anc H anc'
  have p := arranged I bs [] ts
  have a := (Loops.arcs_perm p).length_eq
  have c := p.length_eq
  have h := Loops.put_size H (arrange I bs [] ts)
  rw [addTo,List.length_append,List.length_singleton]
  change (Loops.put H (arrange I bs [] ts)).length + 1 ≤ _
  omega

theorem fixed_pair (hist : History I A lam fs s) (ord : anc ⊆ anc' ∨ anc' ⊆ anc)
    (l : anc ⊆ pins) (r : anc' ⊆ pins)
    (base : Loops.Extra I A anc (accepts Z.allowed) H)
    (done : Loops.Extra I A anc' (accepts Z.allowed) K)
    (room : τ ≤ Loops.saving I fs anc H + profit I (unpaid fs anc H anc') K) :
    Funded I A fs pins Z τ (H ++ K) := by
  have h := moving hist ord l r base done (G := []) (κ := 0) (τ := τ)
    ⟨.nil ..,Rat.le_refl⟩ (by grind)
  simpa using h

theorem add_spec (hist : History I A lam fs s) (pin : A x)
    (ord : anc ⊆ anc' ∨ anc' ⊆ anc) (l : anc ⊆ pins) (r : anc' ⊆ pins)
    (fx : ∀ z ∈ pins, A z) (base : Loops.Extra I A anc (accepts Z.allowed) H)
    (g : Rings Z anc' ts) (nn : 0 ≤ κ)
    (each : ∀ q ∈ ts, total (metric I) q.arcs ≤ κ)
    (start : τ+κ+κ ≤ Loops.saving I fs anc H)
    (finish : τ+κ+κ ≤ Loops.saving I fs anc H + profit I (unpaid fs anc H anc') (arcs ts)) :
    Through (Step I A fs pins Z τ) (addTo I fs anc H anc' ts) H (H ++ arcs ts) ∧
    Funded I A fs pins Z τ (H ++ arcs ts) := by
  let bs := unpaid fs anc H anc'
  let us := arrange I bs [] ts
  have p : us.Perm ts := arranged I bs [] ts
  have a := Loops.arcs_perm p
  have fy : ∀ z ∈ anc', A z := fun _ m => fx _ (r m)
  have first : Through (Step I A fs pins Z τ) (Loops.put H us) H (H ++ arcs us) := by
    have safe : Loops.Safe (profit I bs) (τ+κ+κ-Loops.saving I fs anc H) [] us := by
      apply safe_arrange
      · rw [profit_zero]; grind
      rw [List.nil_append]; unfold bs; grind
    have loops : ∀ q ∈ us, Loops.Loop I A anc' (accepts Z.allowed) κ q :=
      fun q m => as_loop g fy (p.mem_iff.mp m) (each _ (p.mem_iff.mp m))
    have h := put_safe hist ord l r base (.nil ..) nn loops safe
    simpa only [List.append_nil] using h
  have end₁ := fixed_pair hist ord l r base (extra_paths I (perm_rings us p g) fy) (τ := τ)
    (by rw [profit_perm I _ a]; grind)
  have end₂ := fixed_pair hist ord l r base (extra_paths I g fy) (τ := τ) (by grind)
  refine ⟨first.append (.step (.head _) ?_),end₂⟩
  refine ⟨0,Rat.le_refl,Edit.same I pin Rat.le_refl (a.append_left H),?_,?_⟩
  · simpa only [Rat.add_zero] using end₁
  simpa only [Rat.add_zero] using end₂

end Orienteering.Discount.Landmark
