import Orienteering.SeriesSaving

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}


/-- For each walk it suffices to try the first and last positions
in the remaining order. The program need not evaluate dual prices. -/
def orders : List (Trip V) → List (List (Trip V))
  | [] => [[]]
  | r::rs => (orders rs).flatMap fun s => [r::s, s ++ [r]]

omit [DecidableEq V] in
theorem orders_size (rings : List (Trip V)) :
    (orders rings).length ≤ 2^rings.length := by
  induction rings with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [orders,List.length_cons,Nat.pow_succ]
    exact Nat.le_trans (flat_bound (fun _ _ => Nat.le_refl 2)) (Nat.mul_le_mul_right 2 ih)

omit [DecidableEq V] in
theorem ordered (m : ts ∈ orders rings) : ts.Perm rings := by
  induction rings generalizing ts with
  | nil =>
    have eq := List.eq_of_mem_singleton m
    subst ts; exact .nil
  | cons r rs ih =>
    obtain ⟨u,mu,mm⟩ := List.mem_flatMap.mp m
    have p := ih mu
    rcases List.mem_cons.mp mm with rfl | one
    · exact .cons _ p
    have eq := List.eq_of_mem_singleton one
    subst ts
    exact List.perm_append_comm.trans (.cons _ p)

omit [DecidableEq V] in
theorem arcs_perm (p : ts.Perm ps₀) : (arcs ts).Perm (arcs ps₀) := by
  induction p with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left _
  | swap x y l =>
    simpa only [arcs,List.flatMap_cons,List.append_assoc] using
      ((List.perm_append_comm (l₁ := y.arcs) (l₂ := x.arcs)).append_right (arcs l))
  | trans _ _ u v => exact u.trans v

inductive Safe (φ : Pairs V → Rat) (τ : Rat) : Pairs V → List (Trip V) → Prop where
  | stop {H} : τ ≤ φ H → Safe φ τ H []
  | add {H z ts} : τ ≤ φ H → Safe φ τ (H ++ Trip.arcs z) ts → Safe φ τ H (z::ts)

omit [DecidableEq V] in
theorem Safe.last (p : Safe φ τ H ts) (z : Trip V)
    (ok : τ ≤ φ ((H ++ arcs ts) ++ z.arcs)) : Safe φ τ H (ts ++ [z]) := by
  induction p with
  | stop h =>
    exact .add h (.stop (by simpa [arcs] using ok))
  | add h _ ih =>
    exact .add h (ih (by simpa only [arcs,List.flatMap_cons,List.append_assoc] using ok))

theorem order (hist : History I A lam fs s)
    (start : τ ≤ saving I fs anchors H) (finish : τ ≤ saving I fs anchors (H ++ arcs rings)) :
    ∃ ts ∈ orders rings, Safe (saving I fs anchors) τ H ts := by
  induction rings generalizing H with
  | nil => exact ⟨[],.head _,.stop start⟩
  | cons z rings ih =>
    have eq : H ++ arcs (z::rings) = (H ++ z.arcs) ++ arcs rings := by
      simp only [arcs,List.flatMap_cons,List.append_assoc]
    rw [eq] at finish
    by_cases good : τ ≤ saving I fs anchors (H ++ z.arcs)
    · obtain ⟨ts,m,d⟩ := ih good finish
      exact ⟨_,List.mem_flatMap.mpr ⟨_,m,.head _⟩,.add start d⟩
    have p : ((H ++ z.arcs) ++ arcs rings).Perm ((H ++ arcs rings) ++ z.arcs) := by
      simp only [List.append_assoc]
      exact List.perm_append_comm.append_left _
    rw [perm_eq hist _ p] at finish
    have loss := diminishing hist (H := H) (K := H ++ arcs rings)
      (fun _ m => List.mem_append.mpr (.inl m)) anchors z.arcs
    have ok : τ ≤ saving I fs anchors (H ++ arcs rings) := by grind
    obtain ⟨ts,m,d⟩ := ih start ok
    have w := ((arcs_perm (ordered m)).append_left H).append_right z.arcs
    exact ⟨_,List.mem_flatMap.mpr ⟨_,m,.tail _ (.head _)⟩,
      d.last z (by rw [perm_eq hist _ w]; exact finish)⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
