import Orienteering.BandAxisExtremes

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}


omit [DecidableEq V] in
theorem Beside.sub (h : Beside vs us e) (small : zs ⊆ us) : Beside vs zs e :=
  h.imp (fun l u m => l u (small m)) (fun r u m => r u (small m))

omit [DecidableEq V] in
theorem tail_chain (tr : Trail x z fs) (sub : List.IsInfix (chain x (fs++gs)) vs) :
    List.IsInfix (chain z gs) vs := by
  obtain ⟨l,_,eq,_⟩ := split_chain tr gs
  rw [eq] at sub
  exact List.infix_append_right.trans sub

theorem Sequence.place_windows (s : Sequence c I a g x y es ps ds n)
    (nd : vs.Nodup) (ed : Strip.Ends X y vs)
    (sub : List.IsInfix (chain x es) vs)
    (side : ∀ e ∈ bs, e ∈ gaps ps ∨ Beside vs (chain x es) e) :
    Windows c I a X y g vs bs ps ds n := by
  induction s with
  | done => exact .stop
  | @gap x z y fs gs ps ds n tr _ tail ih =>
    refine .gap tail.path.2.1 (ih ed (tail_chain tr sub) ?_)
    intro e me
    rcases side _ me with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · exact .inr (.inr (fun u mu =>
          (across tr (Carve.Band.last_mem tr) mu).lift sub))
      exact .inl m
    exact .inr (m.sub (chain_right tr gs).subset)
  | @win x z y h qs fs gs ps ds M n w sep tail ih =>
    obtain ⟨r,lim,pw⟩ := w.apart
    have st := w.fixed
    rw [tail.path.2.1] at st
    have small := (chain_left x fs gs).trans sub.sublist
    refine .win st small.subset (strict_sides nd ed small w.nonempty ?_) sep
      w.count w.contained lim pw w.backward (ih ed (tail_chain w.fixed.path sub) ?_)
    · intro e m
      rcases side e m with m|m
      · exact .inl (fun u mu => (across w.fixed.path mu (tail.ends e m).1).lift sub)
      exact m.sub (chain_left x fs gs).subset
    intro e m
    exact (side e m).imp_right (fun h => h.sub (chain_right w.fixed.path gs).subset)

theorem Sequence.windows (s : Sequence c I a g x y es ps ds n)
    (nd : (chain x es).Nodup) :
    Windows c I a x y g (chain x es) (gaps ps) ps ds n :=
  s.place_windows nd ⟨⟨_,rfl⟩,last_of_chain s.path.1⟩ (List.infix_refl _) (fun _ m => .inl m)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
