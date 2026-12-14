import Orienteering.BandCommonWeighted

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

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


variable {P B : Region V} {d₀ : Frame V}

omit [DecidableEq V] in
/-- Pruning from a marked vertex cannot leave B if exits inside
the connected region P stay in B. -/
theorem confined (h : Blocks T E U F) (live : Live T E U)
    (safe : Safe T x) (root : U x) (tag : Marked T E U y)
    (near : T.block B) (start : B x) (hit : B y)
    (sub : Sub B P) (conn : Connected E U P)
    (step : ∀ ⦃D i j⦄, T.rule D → D i → B i → P j → E.edge i j → ¬ D j → B j) :
    ∀ v, U v → ¬ F v → B v := by
  induction h generalizing y with
  | stop => exact fun _ m no => False.elim (no m)
  | @cut W D Z rule leaf tail ih =>
    have tagD := tag rule leaf
    have inc : Sub D B := by
      rcases T.nested (T.member rule) near with a|a|a
      · exact a
      · exact False.elim (safe rule (a start))
      exact False.elim (a tagD hit)
    have part := live.part root safe rule leaf
    obtain ⟨p,q,cut⟩ := leaf
    have next : Marked T E (rest W D) q :=
      fun _ b e => part.mark (fun d _ => live.rules d (T.member d) (fun _ t => t))
        cut b (fun _ _ => trivial) e
    have hq : B q := by
      obtain ⟨i,j,cij,_,pj⟩ := conn D p x cut.1.1 (sub (inc cut.1.2.2.1))
        root (sub start) cut.1.2.2.1 (safe rule)
      rw [← (cut.2 i j cij).2]
      exact step rule cij.2.2.1 (inc cij.2.2.1) pj cij.2.2.2.2 cij.2.2.2.1
    intro w m no
    by_cases inside : D w
    · exact inc inside
    exact ih (live.remove root safe rule ⟨p,q,cut⟩) ⟨root,safe rule⟩ next hq
      (conn.remove cut) w ⟨m,inside⟩ no

end Virtual
end Orienteering.Growth.Completion
