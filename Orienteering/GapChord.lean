import Orienteering.GapRoute

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}

variable {allowed : V × V → Bool} {β W : Rat} {L R : Slot V → Rat} {G : Prune.Graph V}


variable {Z : Region V} {δ : Rat}

/-- Look only in the real component of x. If that component does not
reach y, the prescribed paths must have an endpoint in it. -/
def contacts (I : Instance V) (x : V) (H es : Pairs V) :=
  (H.flatMap fun e => [e.1,e.2]).filter fun z => decide (Link I es x z)

theorem contact_iff : u ∈ contacts I x H es ↔ onPath H u ∧ Link I es x u := by
  simp [contacts,onPath]

theorem hit_contact (conn : Link I (H ++ es) x y) (no : ¬ Link I es x y) :
    ∃ u, u ∈ contacts I x H es := by
  obtain ⟨u,v,yes,bad,h⟩ := cut (D := fun v => Link I es x v) conn rfl no
  refine ⟨u,contact_iff.mpr ⟨?_,yes⟩⟩
  rcases h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact ⟨_,h,.inl rfl⟩
    exact False.elim (bad (yes.trans (at_edge I (e := (u,v)) h)))
  rcases List.mem_append.mp h with h | h
  · exact ⟨_,h,.inr rfl⟩
  exact False.elim (bad (yes.trans (at_edge I (e := (v,u)) h).symm))

def port (I : Instance V) (x : V) (H es : Pairs V) := (contacts I x H es).headD x

theorem port_spec (conn : Link I (H ++ es) x y) (no : ¬ Link I es x y) :
    onPath H (port I x H es) ∧ Link I es x (port I x H es) := by
  obtain ⟨u,m⟩ := hit_contact conn no
  apply contact_iff.mp
  unfold port
  cases h : contacts I x H es with
  | nil => simp [h] at m
  | cons z zs => exact .head _

def chord (I : Instance V) (x y : V) (H es : Pairs V) :=
  if Link I es x y then (x,x) else (port I x H es,port I y H es)

theorem chord_spec (conn : Link I (H ++ es) x y) (nn : 0 ≤ δ)
    (small : ∀ u v, onPath H u → onPath H v → I.d u v ≤ δ) :
    let e := chord I x y H es
    Link I (e::es) x y ∧ metric I e ≤ δ := by
  have more (e : V × V) (x y : V) (h : Link I es x y) : Link I (e::es) x y :=
    lift h (fun d m => at_edge I (.tail _ m))
  simp only [chord]
  split
  · next yes => exact ⟨more _ _ _ yes,by simpa only [metric,I.diag] using nn⟩
  next no =>
    obtain ⟨a,l⟩ := port_spec conn no
    obtain ⟨b,r⟩ := port_spec (x := y) (y := x) conn.symm (fun h => no h.symm)
    let e := (port I x H es,port I y H es)
    have join := at_edge (e := e) (es := e::es) I (.head _)
    exact ⟨(more e _ _ l).trans (join.trans (more e _ _ r).symm),small _ _ a b⟩

end Gap
end Orienteering.Discount
