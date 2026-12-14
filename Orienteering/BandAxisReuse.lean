import Orienteering.BandAxisPack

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

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

theorem same_directed (d : Directed I g n k x y qs es pieces) (path : Trail x y es)
    (agree : Agrees I J (chain x es)) :
    Directed J g n k x y qs es pieces := by
  let X := chain x es
  let val (e : V × V) : Rat := if e.1 ∈ X ∧ e.2 ∈ X then 0 else 1
  have sym (u v : V) : val (u,v) = val (v,u) := by simp [val,and_comm]
  have zero : total val (pieces.flatten.flatMap Trip.arcs) = 0 := by
    rw [d.cost val sym,← sum_zero es]
    exact congr_total _ (fun _ m => if_pos (member_arc path m))
  refine ⟨d.paths,?_,d.tags,d.count,d.size,d.net,d.cost⟩
  intro t mt
  have sh := d.short _ mt
  obtain ⟨l,r⟩ := d.tags _ mt
  refine ⟨by rw [agree _ l _ r]; exact sh.span,sh.trace,sh.len,?_⟩
  intro e me
  have onPath : e.1 ∈ X ∧ e.2 ∈ X := by
    have h := one_le (pieces.flatten.flatMap Trip.arcs) (f := val)
      (fun _ _ => by unfold val; split <;> decide) (x := e) (List.mem_flatMap.mpr ⟨_,mt,me⟩)
    rw [zero] at h
    by_cases m : e.1 ∈ X ∧ e.2 ∈ X
    · exact m
    rw [show val e = 1 from if_neg m] at h
    exact False.elim (Rat.not_le.mpr (by decide : (0:Rat) < 1) h)
  rw [agree _ l _ onPath.1,agree _ l _ onPath.2]
  exact sh.close _ me

theorem same_selected (s : Carve.Selected I g r D K m clusters T E ds)
    (tag : Tagged vs T) (agree : Agrees I J vs) :
    Carve.Selected J g r D K m clusters T E ds := by
  refine ⟨s.sub,s.hit,s.avoids,s.net,s.size,s.links,?_⟩
  obtain ⟨u,v,l,b,lim⟩ := s.paid
  have eq : total (metric J) ds = total (metric I) ds := by
    apply congr_total
    intro e me
    obtain ⟨⟨p,mp,hp⟩,q,mq,hq⟩ := s.links e me
    exact agree e.1 (hp ▸ (tag _ mp).1) e.2 (hq ▸ (tag _ mq).2)
  exact ⟨u,v,l,b,by rw [eq]; exact lim⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
