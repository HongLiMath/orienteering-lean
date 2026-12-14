import Orienteering.CarveArcs
import Orienteering.CarveReduction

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


theorem network_count (I : Instance V) (a b : V) (R : Rat) :
    (s.network I a b R).arcs.length ≤ arcsBound I.vertices.length + s.extraCount I.vertices.length := by
  rw [network]
  split
  · rename_i pos
    rw [s.book_eq]
    exact Nat.le_trans (augment I a b (onlyFields I a b R (outside R)) (s.additions I a b R))
      (Nat.add_le_add (field_arcs I a b R (outside R) pos) (s.extra_count I a b R))
  exact Nat.zero_le _

theorem uniform_network :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (R : Rat),
      (s.network I a b R).arcs.length ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := arcs_poly.plus s.extra_poly
  exact ⟨C,k,fun _ _ I a b R => Nat.le_trans (s.network_count I a b R) (h _)⟩

end Scales

end Orienteering.Discount.Carve
