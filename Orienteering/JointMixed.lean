import Orienteering.JointLayer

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

namespace Joint
open Classical Virtual
noncomputable section
variable {H' K : Pairs V} {ls ms vs' : List V} {δ : Rat}
  {h : History I A lam fs s} {P : Region V → Prop} {k : Nat}

open Series
variable {narrow broad : List V} {U₀ : Pairs V}


/-- A single accounting rule for paths with nested anchor sets.
Either type of path can claim a block. A block is paid for only once. -/
def either (K : Pairs V) (narrow : List V) (H : Pairs V) (broad : List V) (D : Region V) :=
  credit K narrow D ∨ credit H broad D

theorem exit (path : Rooted I A anchors H) (sub : H ⊆ U₀) (paid : credit H anchors D) :
    ∃ x y, D x ∧ y ∈ anchors ∧ A y ∧ ¬ D y ∧
      (seed I U₀).name x = (seed I U₀).name y := by
  obtain ⟨⟨x,m,hx⟩,avoid⟩ := paid
  obtain ⟨y,my,fy,e⟩ := path _ sub x m
  exact ⟨x,y,hx,my,fy,fun h => avoid ⟨_,my,h⟩,e⟩

theorem mixed (sub : narrow ⊆ broad)
    (l : Rooted I A narrow K) (r : Rooted I A broad H)
    (left : K ⊆ U₀) (right : H ⊆ U₀) (all : Anchored I A U₀ anchors) :
    Claim I A U₀ (either K narrow H broad) := by
  refine ⟨extend all,?_,?_⟩
  · rintro D (paid | paid)
    · obtain ⟨x,y,a,_,_,b,e⟩ := exit l left paid
      exact ⟨x,y,a,b,e⟩
    obtain ⟨x,y,a,_,_,b,e⟩ := exit r right paid
    exact ⟨x,y,a,b,e⟩
  intro q name cell link v used
  have toRoot (z : V) (yes : credit K narrow (q.cell z)) :
      ∃ a, A a ∧ ¬ either K narrow H broad (q.cell a) ∧ name z = name a := by
    obtain ⟨x,y,a,m,p,_,e⟩ := exit l left yes
    have off : ¬ either K narrow H broad (q.cell y) :=
      fun h => h.elim (fun u => u.2 ⟨y,m,rfl⟩) (fun u => u.2 ⟨y,sub m,rfl⟩)
    exact ⟨y,p,off,(cell a).symm.trans (link e)⟩
  rcases used with yes | yes
  · exact toRoot _ yes
  obtain ⟨x,y,a,m,p,_,e⟩ := exit r right yes
  have reach := (cell a).symm.trans (link e)
  by_cases hit : credit K narrow (q.cell y)
  · obtain ⟨z,p,off,b⟩ := toRoot _ hit
    exact ⟨z,p,off,reach.trans b⟩
  exact ⟨y,p,fun h => h.elim hit (fun c => c.2 ⟨y,m,rfl⟩),reach⟩

end
end Joint

end Restricted

end Orienteering.Growth.Completion
