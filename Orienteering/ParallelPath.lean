import Orienteering.ParallelLabels
import Orienteering.LandmarkRemaining

namespace Orienteering.Program.Parallel

open DP
variable {V : Type} {I : Instance V} {a b : V} {f : Nat → Nat}
    {s : Slot V} {e : Arc V} {l : Line V} {lam δ q x fee R : Rat}
    {slots : List (Slot V)} {z : Stage V} {ss : List (Stage V)}
    {N M : Network V} {i j n : Nat}

open Growth.Completion.Restricted.Series.Landmarks
variable [DecidableEq V] {D G : Builder V} {o : List V} {p r : Labels V}

theorem lift_record (u : Embeds (D a b R) (G a b R) f)
    (valid : Valid I a b (G a b R) p) (source : AtPath I D a b o R) :
    AtPath I G a b o R := by
  obtain ⟨_,z,ss,init,chain,all⟩ := source
  have c := linked f chain
  rw [← low f z.slots] at c
  refine ⟨⟨p,valid⟩,stage f z,ss.map (stage f),init,c,?_⟩
  intro w m
  change w ∈ (z::ss).map (stage f) at m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact u.prove (all v mv)

def union (D G : Builder V) : Builder V := fun a b R => combine (D a b R) (G a b R)

theorem either (h : Ends I a b (D a b R) p) (g : Ends I a b (G a b R) r)
    (source : AtPath I D a b o R ∨ AtPath I G a b o R) :
    AtPath I (union D G) a b o R := by
  have v := (together h g).valid
  rcases source with l|r
  · exact lift_record (first_side _ h.pos) v l
  exact lift_record (second_side _ g.pos) v r

open Growth.Completion.Restricted.Series.Loops

theorem book (I : Instance V) (a b : V) (w : Book V) :
    Ends I a b (w.network I a b) (w.states I a b) := by
  refine ⟨networkAt_valid ..,Nat.succ_pos _,rfl,?_⟩
  simp [Book.states,Book.network,Growth.Completion.Restricted.Series.Loops.labels,atPort,networkAt]

end Orienteering.Program.Parallel
