import Orienteering.BandBuilder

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
    {vs o : List V} {finish : V}

def windowExtraCount (N : Nat) := Strip.space N * (Strip.space N * (N * (s.listBound N + Band.routeBound s (extra/2+1) N +
  Band.Boundary.Whole.Expanded.bound (extra/2+1) N)))

theorem windowExtra_poly : Poly s.windowExtraCount := by
  have h : Poly Strip.space := (Poly.constant 2).plus (Poly.square.times (Poly.constant 2))
  exact h.times (h.times (Poly.input.times ((s.list_poly.plus (Band.routes_poly s (extra/2+1))).plus
    (Band.Boundary.Whole.Expanded.bound_poly (extra/2+1)))))

theorem windowExtra_count (I : Instance V) (a b : V) (R : Rat) :
    (s.windowAdditions I a b R).length ≤ s.windowExtraCount I.vertices.length := by
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul (Strip.states_le I) (Nat.le_refl _))
  intro i _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul (Strip.states_le I) (Nat.le_refl _))
  intro j _
  apply flat_size
  intro y _
  rw [List.length_map]
  let J := muted I (regionMask I a i j)
  rw [windowOffered,Band.trial,List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (s.list_count J a (Strip.loc a b i) y R)
    (Band.routes_le s J a R (extra/2+1)))
    (Band.Boundary.Whole.Expanded.schedule_le J a R (Strip.loc a b i) y (extra/2+1))


theorem windowBook_eq (I : Instance V) (a b : V) (R : Rat) :
    let B := onlyFields I a b R (outside R)
    s.windowBook I a b R = { B with fixed := B.fixed ++ s.windowAdditions I a b R } := by
  let d := simpleFields I a b R (outside R)
  let ports := borders I a b ++ d.extraPorts
  let ls := passesFor I d.extraPorts ++ singles I a b ports
  change _ = { onlyFields I a b R (outside R) with
    fixed := (ls ++ []) ++ s.windowAdditions I a b R }
  rw [List.append_nil]
  rfl


theorem windowNetwork_count (I : Instance V) (a b : V) (R : Rat) :
    (s.windowNetwork I a b R).arcs.length ≤ arcsBound I.vertices.length + s.windowExtraCount I.vertices.length := by
  rw [windowNetwork]
  split
  · rename_i pos
    rw [s.windowBook_eq]
    exact Nat.le_trans (augment I a b (onlyFields I a b R (outside R)) (s.windowAdditions I a b R))
      (Nat.add_le_add (field_arcs I a b R (outside R) pos) (s.windowExtra_count I a b R))
  exact Nat.zero_le _

open Program Poly

def windowFieldSize (N : Nat) := (portTotal N + 1) + (arcsBound N + s.windowExtraCount N)

theorem windowFieldSize_poly : Poly s.windowFieldSize :=
  (ports_poly.plus (constant 1)).plus (arcs_poly.plus s.windowExtra_poly)

theorem windowFieldSize_bound (I : Instance V) :
    Counts I (s.windowNetwork I) (s.windowFieldSize I.vertices.length) := by
  intro a b _ R _
  refine ⟨?_,Nat.le_trans (s.windowNetwork_count I a b R) (Nat.le_add_left _ _)⟩
  unfold windowFieldSize
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [windowNetwork]
  split
  · exact Nat.succ_le_succ (simple_count I a b R (outside R)).1
  exact Nat.zero_le _

end Scales

end Orienteering.Discount.Carve
