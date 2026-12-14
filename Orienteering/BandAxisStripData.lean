import Orienteering.BandAxisAmortize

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

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


/-- These conditions concern the comparison segment only. In particular
they do not mention a cut, a chosen multiplier or an interpolating forest. -/
structure Segment (c : Parameters) (I : Instance V) (a : V) (g β R : Rat)
    (k k' : Nat) (x y : V) (es : Pairs V) (ps : List (Part V)) (ds : Pairs V) (n : Nat) : Prop where
  seq : Sequence c I a g x y es ps ds n
  once : (chain x es).Nodup
  lim : Strip.Limited I a R (chain x es)
  small : Strip.Small I a R (chain x es)
  nets : Nets c I g β k k' (chain x es)
  hit : Contacts I a R β (markers x y ps) (chain x es)
  order : InSequence I a (markers x y ps) (chain x es)
  size : ps.length ≤ c.M
  cap : 2+(markers x y ps).length+3*n+n*(k'+1) ≤ c.M
  fine : n*(k+1) ≤ c.U
  cost : total (metric I) (links ps) ≤ (c.C:Rat)*g

theorem Segment.inherit (s : Segment c I a g β R k k' x y es ps ds n)
    (seq : Sequence c I a g u v fs ps₁ ds₁ n₁)
    (sub : List.IsInfix (chain u fs) (chain x es))
    (keep : (markers u v ps₁).Sublist (markers x y ps)) (sm : n₁ ≤ n)
    (len : ps₁.length ≤ ps.length)
    (price : total (metric I) (links ps₁) ≤ total (metric I) (links ps)) :
    Segment c I a g β R k k' u v fs ps₁ ds₁ n₁ := by
  have k₁ := Nat.mul_le_mul_right (k'+1) sm
  have k₂ := Nat.mul_le_mul_right (k+1) sm
  have bound := s.cap
  have len' := keep.length_le
  exact ⟨seq,s.once.sublist sub.sublist,limited_infix s.lim sub,small_infix s.small sub,
    s.nets.part sub,restrict_contacts s.hit sub keep.subset seq.inside,
    s.order.restrict keep.subset sub,Nat.le_trans len s.size,by omega,
    Nat.le_trans k₂ s.fine,Rat.le_trans price s.cost⟩

theorem Segment.choose (s : Segment c I a g β R k k' x y es ps ds n) :
    ∃ w ∈ guesses I c.M c.U, w.steps = ps ∧ mandatory x y w ⊆ w.anchors ∧
      Sampling c I x g β w (chain x es) :=
  (s.seq.windows s.once).choice s.nets (.head _) (Carve.Band.last_mem s.seq.path.1)
    s.seq.inside (by have := s.cap; omega) s.size s.cap s.fine

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
