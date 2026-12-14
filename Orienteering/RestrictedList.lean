import Orienteering.RestrictedChange
import Orienteering.Expansion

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

open Virtual
variable {H' : Pairs V} {vs' ls ms : List V} {δ : Rat}

variable {h : History I A lam fs s}


/-- The program tries all blocks of the current record. It never needs
the reward quota or the comparison path to select a block. -/
def candidatesFor (I : Instance V) (b : Plan V) (H' : Pairs V) (fs : List (Frame V)) (s : State V) :=
  (blockList I fs s).flatMap fun p => change b H' I fs s (I.vertices.filter p)

def cap (n : Nat) := ((3*n+1)*n) * (n + n*(2*n))

theorem candidates_size (h : History I A lam fs s) (b : Plan V) (H' : Pairs V) :
    (candidatesFor I b H' fs s).length ≤ cap I.vertices.length ∧
      ∀ e ∈ candidatesFor I b H' fs s, e.credit ≤ value I (e.emit ++ [b.y]) := by
  constructor
  · apply Nat.le_trans (show (candidatesFor I b H' fs s).length ≤ (blockList I fs s).length *
      (I.vertices.length + I.vertices.length*(2*I.vertices.length)) from
        flat_bound (fun _ _ => (change_size ..).1))
    rw [blockList_size]
    have := h.rank
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  intro e m
  obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp m
  exact (change_size ..).2 _ mem

theorem selected (h : History I A lam fs s) (span : ∀ v, s.rep v = s.rep x)
    (fixed : A x = true) (q : State V) (X : Region V) :
    ∃ p ∈ blockList I fs s,
      Truncation (Block fs s) (enlarge A q X) (members (I.vertices.filter p)) := by
  have fullBlock : Block fs s full := .inr ⟨x,by
    funext v
    exact propext (iff_of_true trivial (span v))⟩
  obtain ⟨B,cut⟩ := truncate_exists (T := h.hierarchy) (X := enlarge A q X) (x := x) I fullBlock
    (.inr ⟨x,fixed,rfl⟩) (fun _ m => m)
  obtain ⟨p,mp,eq⟩ := listed_block h cut.block
  exact ⟨p,mp,eq.symm ▸ cut⟩

theorem from_menu (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (nn : 0 ≤ δ)
    (merged : Merged (sample I A lam t) b.H)
    (more : Merged (sample I A lam t) H')
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (l : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (suit : Suitable I A b β W L R) (next : Suitable I A (reroute b H') β W L R)
    (paths : Anchored I A b.H anchors) (newPaths : Anchored I A H' anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (cut : Truncation (Block (run I A lam).periods (run I A lam).last)
      (enlarge A (sample I A lam t) (vertices b.x b.y zs)) (members ls))
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : change b H' I (run I A lam).periods (run I A lam).last ls ⊆ slot.menu) :
    let fs := (run I A lam).periods
    let old := value I (clip I b.H fs ls)
    let new := value I (clip I H' fs ls)
    let fee := bill b I fs rows zs anchors W L R 0 0 t + δ
    Bridge slot (4*lam) fee old new ∧ Bridge slot (4*lam) fee new old := by
  have k : Terms (record I A nonneg).1 (sample I A lam t) t b ls zs anchors rows β W L R slot :=
    ⟨l,clock I A nonneg pos,suit,Growth.connected I nonneg suit.fixed,paths,merged,incl,cut,target,base⟩
  obtain ⟨u,v,loss,on⟩ := locate p nonneg pos merged eq
  exact k.both p next newPaths more loss on nn rise items


end Restricted

end Orienteering.Growth.Completion
