import Orienteering.BandPreserve

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

theorem paid (nn : 0 ≤ t) (m : 0 < (working I p z t nn).w v) :
    image I p z t v = v ∧ (working I p z t nn).w v = I.w v := by
  change 0 < if keep I p z t v then I.w v else 0 at m
  by_cases h : keep I p z t v
  · exact ⟨kept h,if_pos h⟩
  rw [if_neg h] at m
  exact False.elim (Rat.lt_irrefl m)

theorem Contact.return_walk [DecidableEq V]
    (h : Contact I a z R t c (route x y xs)) (w : List V) :
    let J := working I (I.d a) z t h.nn
    let ws := w.map (image I (I.d a) z t)
    length I x y ws ≤ length J x y w ∧ reward J x y w ≤ reward I x y ws := by
  intro J ws
  have d := back_length (I:=I) (J:=J) (image I (I.d a) z t)
    (below I (I.d a) z h.nn) x y w
  have r := back_reward (I:=I) (J:=J) (image I (I.d a) z t)
    rfl (fun _ m => paid h.nn m) x y w
  obtain ⟨l,u⟩ := Strip.endpoints (Strip.route_ends x y xs)
  rw [kept (h.keep_all l),kept (h.keep_all u)] at d r
  exact ⟨d,r⟩

theorem high_portal (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t)
    (legal : ∀ e ∈ es, allowed (projection I p z t) z t e) :
    let q := fun v => -projection I p z t v
    Gap.Portal (working I p z t nn) es q z (left q z t) t (505*t) := by
  intro q
  refine .inr ⟨⟨by simp [left],?_,?_⟩,rfl⟩
  · intro u v m h
    have ok : allowed (projection I p z t) z t (u,v) :=
      m.elim (legal _) (fun e => (swap _ z t u v).symm ▸ legal _ e)
    simp only [allowed,decide_eq_true_eq] at ok
    unfold q at h ⊢
    grind
  intro v lo hi
  unfold q at lo hi
  exact within nn (decide_eq_true ⟨by grind,by grind⟩)

end Orienteering.Discount.Carve.Band.Boundary
