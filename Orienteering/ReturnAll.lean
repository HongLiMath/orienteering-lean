import Orienteering.ReturnOne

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

namespace Return
open Virtual Addition
variable {l r limit η τ : Rat} {K : Region V} {qs : List (V → Bool)}
  {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V}


def release (I : Instance V) (b : Plan V) (fs : List (Frame V)) (s : State V) (xs : List V) :
    List (V → Bool) → List (Arc V)
  | [] => []
  | p :: ps => removeOne I b fs s xs (p :: ps) p ++ release I b fs s xs ps

theorem release_size (I : Instance V) (b : Plan V) (fs : List (Frame V)) (s : State V)
    (xs : List V) (ps : List (V → Bool)) :
    (release I b fs s xs ps).length ≤ ps.length*I.vertices.length ∧
    ∀ e ∈ release I b fs s xs ps, e.credit ≤ value I (e.emit ++ [b.y]) := by
  induction ps with
  | nil => simp [release]
  | cons p ps ih =>
    rw [release,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    refine ⟨Nat.add_le_add ih.1 (List.length_take_le ..),?_⟩
    intro e m
    rcases List.mem_append.mp m with a | a
    · exact ((b.entries_size I fs _ _).2 e (List.mem_of_mem_take a)).1
    exact ih.2 e a

theorem tail_le (a : Allowed I A lam μ err fs s us X (p :: ps)) (fixed : A x = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (used : Prune.Sub (onPath H) (members xs)) :
    score I H fs xs ps ≤ value I (bigger I H fs xs (p :: ps) p) := by
  let f := finish I H fs
  have u := a.restrict (qs := ps) (fun _ m => .tail _ m)
  obtain ⟨target,stable⟩ := Wood.survivors_ok f xs (u.lists H).2
  have big := (Wood.survivors_ok f xs ((a.lists H).exceptFor I p).2).1
  have fewer : ∀ ⦃D⦄, (select (a.hierarchy H) (fun D => D ≠ accepts p)).rule D →
      (u.hierarchy H).rule D := by
    rintro D ⟨⟨old | ⟨q,m,eq⟩,out⟩,diff⟩
    · exact ⟨.inl old,out⟩
    rcases List.mem_cons.mp m with same | t
    · subst q; contradiction
    exact ⟨.inr ⟨q,t,eq⟩,out⟩
  have safe := u.fixed H fixed
  have conn := Wood.induced_conn (contains a.hist d used)
  have inc := (more_rules big fewer).preserve target.sub (target.root safe root)
    safe (target.connected conn) stable (fun _ _ _ _ e => e)
  rw [score,Wood.localScore_eq,Strip.same_value]
  exact rewardSet_mono I inc

variable (a₀ : Allowed I A lam μ err fs s us (vertices b.x b.y zs) ps)
  (c₀ : Context I A b fs s q J B t ε anchors zs β W L R)


include a₀ c₀ in
theorem Allowed.release_all (k : Inside b fs s zs B (members xs))
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : release I b fs s xs ps ⊆ slot.menu) :
    Bridge slot (4*μ) (bill b I fs us zs anchors W L R err ε t)
      (score I b.H fs xs ps) (value I (clip I b.H fs xs)) := by
  induction ps with
  | nil =>
    rw [score,masks,List.append_nil]
    exact .stop _
  | cons p ps ih =>
    rw [release] at items
    have first := a₀.one c₀ k p target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    have rest := ih (a₀.restrict (fun _ m => .tail _ m))
      (fun _ m => items (List.mem_append.mpr (.inr m)))
    exact first.append (.decrease (tail_le a₀ c₀.suit.fixed k.block k.root k.used) rest)


end Return

end Restricted

end Orienteering.Growth.Completion
