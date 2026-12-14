import Orienteering.LandmarkStrip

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

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}

variable (par : Parameters c R)
    (available : Equipped c I a z' R (args.makeBook I a z'))


def Enough (c : Config) (I : Instance V) [DecidableEq V] (a b : V) (args : Draft V)
    (R : Rat) (i j : Strip.State V) (vs : List V) :=
  ∃ save k, Portion I a b (args.makeBook I a b) R (fieldAllowance I R R)
    (portId I args i) (portId I args j) vs save k ∧
    k+1 ≤ 2*vs.length ∧ 0 ≤ save + (vs.length:Rat)*Grid.unit I R ∧
    (Contains I a R c vs → saving c ≤ save + (vs.length:Rat)*Grid.unit I R)

include par available in
theorem border
    (ed : Strip.Ends (Strip.loc a z' loS) (Strip.loc a z' hiS) vs)
    (nd : vs.Nodup) (bound : Strip.Limited I a R vs) (sm : Strip.Small I a R vs)
    (sub : Strip.past I a loS ⊆ Strip.past I a hiS) (inside : Strip.Inside I a loS hiS vs) :
    Enough c I a z' args R loS hiS vs := by
  have first : Strip.loc a z' loS ∈ vs := by obtain ⟨_,rfl⟩ := ed.1; exact .head _
  have last : Strip.loc a z' hiS ∈ vs := by
    obtain ⟨_,rfl⟩ := ed.2
    exact List.mem_append.mpr (.inr (.head _))
  have le : 1 ≤ vs.length := by obtain ⟨_,rfl⟩ := ed.1; simp
  have nn := Rat.le_of_lt par.pos
  by_cases big : Contains I a R c vs
  · obtain ⟨u,v,xs,long,_,seg⟩ := big
    have enough : Secured I a z' (args.makeBook I a z') R (fieldAllowance I R R)
        (portId I args loS) (portId I args hiS) vs (saving c) := by
      refine collect_with_sample par long available Rat.le_refl ed nd bound sm ?_ ?_ ?_ seg
      · refine ⟨port_node ..,portId_valid ..,portId_valid ..,?_,?_⟩
        · rw [port_past,port_past]; exact sub
        rw [port_past,port_past]; exact inside
      · rw [OrderedAt,port_past,port_past]
        exact border_order nn (inside _ first).1 (inside _ last).2
      rw [port_node,self_fee]
    obtain ⟨s,k,h,size,saved⟩ := enough
    have pos := par.wp
    exact ⟨s,k,h,by omega,Rat.le_trans (by unfold saving; grind) saved,fun _ => saved⟩
  obtain ⟨s,k,h,size,saved⟩ := border_fields available.scale available.ordinary nn
    Rat.le_refl ed nd bound sm bound sub inside
  exact ⟨s,k,h,by omega,saved,fun h => False.elim (big h)⟩

theorem Enough.join
    (big : 6*R < I.d a y - I.d a x)
    (nd : ((ls++[x])++y::rs).Nodup)
    (left : Enough c I a z' args R loS (.before x y) (ls++[x]))
    (right : Enough c I a z' args R (.after x y) hiS (y::rs)) :
    Enough c I a z' args R loS hiS ((ls++[x])++y::rs) := by
  obtain ⟨s₁,k₁,p,size₁,lo₁,hi₁⟩ := left
  obtain ⟨s₂,k₂,q,size₂,lo₂,hi₂⟩ := right
  have ext := p.link (i₂ := portId I args (.after x y))
    (by rw [port_node]; exact ⟨ls,rfl⟩) (by rw [port_node,port_node]; exact big)
    (long_link I args a z' x y) (portId_valid ..)
    (by rw [port_past,port_past]; exact fun _ m => m)
  refine ⟨_,_,ext.concat q nd,?_,?_,?_⟩
  · rw [List.length_append]; omega
  · rw [List.length_append,Rat.natCast_add,Rat.add_mul]; grind
  intro hit
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  rcases hit.split big with lhit | rhit
  · have := hi₁ lhit; grind
  · have := hi₂ rhit; grind

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
