import Orienteering.BandAxisRelabel

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}


def menuAt (I : Instance V) (a : V) (L : DP.Labels V) (B i j : Nat) (s : DP.Slot V) :=
  {s with menu := s.menu.map (shift I a L B i j)}

omit [DecidableEq V] in
theorem follow (I : Instance V) (a : V) (L : DP.Labels V) (i j : Nat)
    (joins : Program.Joins N t₁ t₂ ss) (sel : DP.Selection ss arcs) :
    let ms := ss.map (menuAt I a L N.sink i j)
    let as := arcs.map (shift I a L N.sink i j)
    Program.Joins (between I a L N i j) (code N.sink i j t₁) (code N.sink i j t₂) ms ∧
      DP.Selection ms as ∧ DP.score as = DP.score arcs ∧
      DP.cost as = DP.cost arcs + potential I a L i t₁ - potential I a L i t₂ := by
  induction joins generalizing arcs with
  | empty =>
    cases sel
    exact ⟨.empty _,.nil,rfl,by simp only [List.map_nil,DP.cost,total]; grind⟩
  | @next u v w s ss here _ ih =>
    cases sel with
    | @cons _ e _ es m rest =>
      obtain ⟨path,sel,score,cost⟩ := ih rest
      obtain ⟨_,l,r⟩ := here _ m
      refine ⟨.next ?_ path,.cons (List.mem_map.mpr ⟨_,m,rfl⟩) sel,?_,?_⟩
      · intro f mf
        obtain ⟨g,m,rfl⟩ := List.mem_map.mp mf
        obtain ⟨k,u',v'⟩ := here _ m
        exact ⟨List.mem_map.mpr ⟨_,k,rfl⟩,congrArg (code N.sink i j) u',
          congrArg (code N.sink i j) v'⟩
      · exact congrArg (e.credit + ·) score
      change e.cost + potential I a L i e.src - potential I a L i e.dst +
          DP.cost (es.map (shift I a L N.sink i j)) =
        e.cost + DP.cost es + potential I a L i u - potential I a L i w
      rw [l,r,cost]
      grind

omit [DecidableEq V] in
theorem follow_all (I : Instance V) (a : V) (L : DP.Labels V) (ne : i ≠ j)
    (joins : Program.Joins N i j ss) (sel : DP.Selection ss arcs) :
    let K := between I a L N i j
    ∃ ms as, Program.Joins K 0 K.sink ms ∧ DP.Selection ms as ∧
      ms.length = ss.length ∧ DP.score as = DP.score arcs ∧
      DP.cost as + Orienteering.Grid.step I a (L.vertex i) (L.vertex j) = DP.cost arcs := by
  obtain ⟨path,pr,gain,cost⟩ := follow I a L i j joins sel
  rw [show code N.sink i j i = 0 by simp [code],
      show code N.sink i j j = N.sink+2 by simp [code,Ne.symm ne]] at path
  refine ⟨_,_,path,pr,List.length_map _,gain,?_⟩
  rw [cost,Orienteering.Grid.step,potential,potential,I.diag]
  grind

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
