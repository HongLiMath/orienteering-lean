import Orienteering.CarvePort
import Orienteering.SeriesFieldPoly

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


def extraCount (N : Nat) := Strip.space N * (Strip.space N * (N * s.listBound N))

theorem extra_poly : Poly s.extraCount := by
  have h : Poly Strip.space := (Poly.constant 2).plus (Poly.square.times (Poly.constant 2))
  exact h.times (h.times (Poly.input.times s.list_poly))

theorem extra_count (I : Instance V) (a b : V) (R : Rat) :
    (s.additions I a b R).length ≤ s.extraCount I.vertices.length := by
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul (Strip.states_le I) (Nat.le_refl _))
  intro i _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul (Strip.states_le I) (Nat.le_refl _))
  intro j _
  apply flat_size
  intro y _
  rw [List.length_map]
  exact s.list_count (muted I (regionMask I a i j)) a (Strip.loc a b i) y R


theorem augment (I : Instance V) (a b : V) (B : Book V) (add : List (Loops.Proposal V)) :
    let next := {B with fixed := B.fixed ++ add}
    (next.network I a b).arcs.length ≤ (B.network I a b).arcs.length + add.length := by
  have count (l r : List (Loops.Proposal V)) (p : Loops.Proposal V → Bool) :
      ((l ++ add ++ r).filter p).length ≤ ((l ++ r).filter p).length + add.length := by
    have := List.length_filter_le p add
    simp only [List.filter_append,List.length_append]
    omega
  simp only [Book.network,Book.all,networkAt,List.length_map,Book.tasks]
  apply count

theorem book_eq (I : Instance V) (a b : V) (R : Rat) :
    let B := onlyFields I a b R (outside R)
    s.book I a b R = { B with fixed := B.fixed ++ s.additions I a b R } := by
  let d := simpleFields I a b R (outside R)
  let ports := borders I a b ++ d.extraPorts
  let ls := passesFor I d.extraPorts ++ singles I a b ports
  change _ = { onlyFields I a b R (outside R) with
    fixed := (ls ++ []) ++ s.additions I a b R }
  rw [List.append_nil]
  rfl

end Scales

end Orienteering.Discount.Carve
