import Orienteering.BandAxisFragment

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


/-- The conservation statements are equalities of ordered lists. In
particular the child windows reuse exactly the original requests, and
no new join is needed between them. -/
structure Halves (c : Parameters) (I : Instance V) (a : V) (g : Rat)
    (x u v y : V) (fs gs : Pairs V) (ps : List (Part V)) (n : Nat)
    (ps₁ ps₂ : List (Part V)) (ds₁ ds₂ : Pairs V) (n₁ n₂ : Nat) : Prop where
  left : Sequence c I a g x u fs ps₁ ds₁ n₁
  right : Sequence c I a g v y gs ps₂ ds₂ n₂
  mass : n₁+n₂ = n
  size : ps₁.length ≤ ps.length ∧ ps₂.length ≤ ps.length
  count : windows ps₁ + windows ps₂ = windows ps
  centres : Search.centres ps₁ ++ Search.centres ps₂ = Search.centres ps
  pairs : reversals ps₁ ++ reversals ps₂ = reversals ps
  joins : links ps₁ ++ links ps₂ = links ps
  keep : ∀ X Y, X ∉ chain v gs → Y ∉ chain x fs →
    (markers X u ps₁ ++ markers v Y ps₂).Sublist (markers X Y ps)

theorem inside_gap (tr : Trail x z (fs++(u,v)::ts))
    (s : Sequence c I a g z y gs ps ds n) :
    Halves c I a g x u v y fs (ts++gs) (.gap (x,z)::ps) n
      (putGap x u fs []) (putGap v z ts ps) [] ds 0 n := by
  obtain ⟨l,r⟩ := cut_trail tr
  obtain ⟨sz₁,w₁,c₁,p₁,j₁⟩ := put_eq x u fs []
  obtain ⟨sz₂,w₂,c₂,p₂,j₂⟩ := put_eq v z ts ps
  refine ⟨?_,s.put r,Nat.zero_add _,?_,?_,?_,?_,?_,?_⟩
  · simpa only [List.append_nil] using
      (Sequence.put (c := c) (I := I) (a := a) (g := g) (.done u) l)
  · simp only [List.length_nil,List.length_cons] at *
    omega
  · simp [w₁,w₂,windows]
  · simp [c₁,c₂,centres]
  · simp [p₁,p₂,reversals]
  · simp [j₁,j₂,links]
  intro X Y nx _
  have away (m : X ∈ chain z gs) : False := nx ((chain_right r gs).subset m)
  exact add_fragment X Y u v x z fs ts (change_first s away v Y)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
