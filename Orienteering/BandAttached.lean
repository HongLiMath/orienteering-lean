import Orienteering.BandPins

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}

theorem Interior.centers (d : Interior I a x y u v R t xs ys) :
    mask I (I.d a) [u,v] t u ∧ mask I (I.d a) [u,v] t v := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends u v ys)
  exact ⟨d.contacts.retained (d.sub.sublist.subset l),
    d.contacts.retained (d.sub.sublist.subset r)⟩

theorem Interior.bounds (d : Interior I a x y u v R t xs ys) :
    u ≠ y ∧ v ≠ x ∧ Ordered (project I (I.d a) x [u,v] t) x y [u,v] [(x,u),(v,y)] t := by
  have := d.first
  have := d.middle
  have := d.last
  have nu : u ≠ y := by grind
  have nv : v ≠ x := by grind
  obtain ⟨l,r⟩ := d.centers
  have h := d.contacts.retained (Strip.endpoints (Strip.route_ends x y xs)).2
  refine ⟨nu,nv,⟨by simp,by simp,?_,?_⟩⟩
  · simp [project,fixed l,fixed r,fixed h,retract_first]
    grind
  simp [project,fixed l,fixed r,nu,nv]
  grind

theorem Interior.setup [DecidableEq V] (d : Interior I a x y u v R t xs ys)
    (paired : Paired (requests u v qs) ts)
    (inside : (channel I (I.d a) u v t A).Legal (arcs ts)) :
    Setup I (I.d a) x y [u,v] t [(x,u),(v,y)] (arcs ts)
      (mark x y u v (requests u v qs)) (I.d a v - I.d a u) := by
  obtain ⟨nu,nv,ord⟩ := d.bounds
  obtain ⟨l,r⟩ := d.centers
  obtain ⟨start,stop⟩ := Strip.endpoints (Strip.route_ends x y xs)
  refine ⟨?_,d.contacts.retained start,d.contacts.retained stop,?_,mark_start ..,
    by simp [mark],ord,channel_edges x y nu nv l r inside,?_⟩
  · intro i j; have := I.triangle a i j; grind
  · simpa using And.intro l r
  have parity := Euler.transfer (Euler.base u v qs) paired.net
  let q := project I (I.d a) x [u,v] t
  have pr : Gap.Pattern q v y [slot q x y t (v,y)] [] 0 :=
    .gap (slot q x y t (v,y)) (.nil y)
  have middle := Gap.Pattern.window parity pr
  have eq : q v - q u + 0 = I.d a v - I.d a u := by
    simp only [q,project,fixed r,fixed l,Rat.add_zero]
  rw [eq,List.append_nil] at middle
  exact .gap (slot q x y t (x,u)) middle

end Orienteering.Discount.Carve.Band.Boundary
