import Orienteering.CarveInsideReturn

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

omit [DecidableEq V] in
theorem trail_at (t : Trail x y es) (m : v ∈ chain x es) :
    ∃ ls rs, Trail x v ls ∧ Trail v y rs ∧ es = ls ++ rs := by
  induction t with
  | nil u =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨[],[],.nil _,.nil _,rfl⟩
  | @cons z x y es p ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨[],_,.nil _,.cons p,rfl⟩
    obtain ⟨ls,rs,l,r,rfl⟩ := ih h
    exact ⟨_,_,.cons l,r,rfl⟩

omit [DecidableEq V] in
theorem trail_pair (t : Trail x y es) (m : (u,v) ∈ Grid.pairs (chain x es)) :
    ∃ ls mid rs, Trail x u ls ∧ Trail u v mid ∧ Trail v y rs ∧ es = ls ++ mid ++ rs := by
  induction t with
  | nil => simp [chain,Grid.pairs] at m
  | @cons z x y es p ih =>
    rcases List.mem_append.mp m with earlier | tail
    · obtain ⟨w,mw,e⟩ := List.mem_map.mp earlier
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨mid,rs,t,r,rfl⟩ := trail_at p mw
      exact ⟨[],_,_,.nil _,.cons t,r,rfl⟩
    obtain ⟨ls,mid,rs,l,t,r,rfl⟩ := ih tail
    exact ⟨_,_,_,.cons l,t,r,rfl⟩

omit [DecidableEq V] in
theorem reverse_inside (m : (u,v) ∈ Grid.pairs (route x y xs)) :
    Pieces x y [(u,v)] (steps x y xs) ∧ u ∈ route x y xs ∧ v ∈ route x y xs := by
  obtain ⟨ls,mid,rs,l,p,r,eq⟩ := trail_pair (trail_steps x y xs) (by rwa [chain_steps])
  obtain ⟨ys,sub⟩ := between m
  have ends := Strip.endpoints (Strip.route_ends u v ys)
  refine ⟨?_,sub.sublist.subset ends.1,sub.sublist.subset ends.2⟩
  rw [eq]
  exact .step (.base l) p r

end Orienteering.Discount.Carve
