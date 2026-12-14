import Orienteering.BandMulti
import Orienteering.PathPayment

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V} {A : V × V → Bool}

/-- Subdividing an edge at one boundary preserves every previously
imposed constraint whose truth is inherited by inner subintervals. -/
theorem refine_edge (I : Instance V) (nn : 0 ≤ t) (zs : List V)
    (cl : Closed p A) (ha : A (u,v)) :
    let J := impose I p t nn zs
    ∃ es, Trail u v es ∧ (∀ e ∈ es, legal p zs t e ∧ A e) ∧
      total (metric J) es ≤ J.d u v := by
  induction zs generalizing A u v with
  | nil =>
    refine ⟨[(u,v)],.cons (.nil _),by simp [legal,ha],?_⟩
    simp only [total,metric,Rat.add_zero]
    exact Rat.le_refl
  | cons z zs ih =>
    let K := impose I p t nn zs
    let J := metricAt K p z t nn
    have step (x y : V) (ok : allowed p z t (x,y)) (ax : A (x,y)) :
        ∃ es, Trail x y es ∧ (∀ e ∈ es, legal p (z::zs) t e ∧ A e) ∧
          total (metric J) es ≤ K.d x y := by
      obtain ⟨ds,h,pass,cost⟩ :=
        ih (closed_both (allowed_closed p z t) cl) (Bool.and_eq_true _ _ |>.mpr ⟨ok,ax⟩)
      refine ⟨ds,h,?_,?_⟩
      · intro e m
        obtain ⟨l,b⟩ := pass e m
        simp only [Bool.and_eq_true] at b
        exact ⟨legal_iff.mpr (List.forall_mem_cons.mpr ⟨b.1,legal_iff.mp l⟩),b.2⟩
      have eq : total (metric J) ds = total (metric K) ds := by
        apply congr_total
        rintro ⟨i,j⟩ m
        exact same K nn ((Bool.and_eq_true _ _ |>.mp (pass (i,j) m).2).1)
      rw [eq]; exact cost
    by_cases ok : allowed p z t (u,v)
    · obtain ⟨ds,h,l,le⟩ := step u v ok ha
      refine ⟨ds,h,l,?_⟩
      change total (metric J) ds ≤ J.d u v
      rw [show J.d u v = K.d u v from same K nn ok]
      exact le
    let w := gate K p z t u v
    obtain ⟨lw,rw'⟩ := two_steps (show close p z t w from gate_close nn) u v
    obtain ⟨al,ar⟩ := cl u w v (inside_gate nn ok) ha
    obtain ⟨ds,l,sl,dl⟩ := step u w lw al
    obtain ⟨fs,r,sr,dr⟩ := step w v rw' ar
    refine ⟨ds ++ fs,l.append r,fun e m => (List.mem_append.mp m).elim (sl e) (sr e),?_⟩
    change total (metric J) (ds ++ fs) ≤ distance K p z t u v
    rw [total_append,distance,if_neg ok]
    change _ ≤ K.d u w + K.d w v
    grind

/-- Cycle deletion gives a horizon independent of the number of boundaries. -/
theorem realize [DecidableEq V] (I : Instance V) (p : V → Rat) (nn : 0 ≤ t)
    (zs : List V) (e : V × V) :
    Gap.Realizable (impose I p t nn zs) (legal p zs t) I.vertices.length e := by
  obtain ⟨u,v⟩ := e
  let J := impose I p t nn zs
  have cl : Closed p (fun _ => true) := by intro _ _ _ _ _; exact ⟨rfl,rfl⟩
  obtain ⟨ds,h,ok,le⟩ := refine_edge (u:=u) (v:=v) I nn zs cl rfl
  obtain ⟨path,nd,sub⟩ := h.simplify
  refine ⟨Discount.simplify ds,path,?_,fun b m => (ok b (sub.subset m)).1,?_⟩
  · have := nodup_bound _ I.vertices nd (fun {_} _ => I.complete _)
    simp only [List.length_cons,List.length_map] at this
    omega
  exact Rat.le_trans (sublist_price sub (metric J) (fun b => J.nonneg _ _)) le

end Orienteering.Discount.Carve.Band.Boundary
