import Orienteering.BandGridWork
import Orienteering.BandPrecision

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

def disk (I : Instance V) (x : V) (t : Rat) (w : V) :=
  decide (I.d x w ≤ envelope I t)

def zoneOf (M A : V → Bool) : Zone V where
  allowed := M
  vet w := !A w
  near _ _ := true

theorem setup (J : Instance V) (paired : Paired (requests x y qs) ts) :
    Setup J (J.d x) x y [] 0 [] (arcs ts)
      (mark x y x y (requests x y qs)) (J.d x y - J.d x x) := by
  have parity := Euler.transfer (Euler.base x y qs) paired.net
  have pat := Gap.Pattern.window (p:=J.d x) parity (.nil y)
  rw [Rat.add_zero,List.append_nil] at pat
  refine ⟨?_,rfl,rfl,by simp,mark_start ..,by simp,⟨by simp,by simp,by simp,by simp⟩,
    by simp,?_⟩
  · intro i j; have := J.triangle x i j; grind
  exact pat

theorem includes (sel : Selection I a R (route x y xs) qs) :
    ∀ z, mark x y x y (requests x y qs) z → z ∈ route x y xs := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends x y xs)
  intro z m
  simp only [mark,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at m
  rcases m with m|⟨e,me,c⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    grind
  have both := request_members l r (fun p h => ends_mem (sel.mem p h)) e me
  exact c.elim (fun eq => eq.symm ▸ both.1) (fun eq => eq.symm ▸ both.2)

theorem credit (hist : History J (mark x y x y ds) lam fs s) (M : V → Bool)
    (ts : List (Trip V)) :
    rebate (Zone.pool J (zoneOf M (mark x y x y ds)) fs ds) ts ≤
      2*prices fs (unit (arcs ts) (ds.map Prod.fst)) := by
  let j : Group V := ⟨zoneOf M (mark x y x y ds),ds⟩
  have sep : Batch.Disjoint [j] := by simp [Batch.Disjoint]
  have skip : ∀ b ∈ [j], ∀ w ∈ ds.map Prod.fst, ¬ b.zone.vet w := by
    intro b m w mw
    rw [List.mem_singleton.mp m]
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mw
    have paid : mark x y x y ds e.1 := Bool.or_eq_true _ _ |>.mpr
      (.inr (List.any_eq_true.mpr ⟨e,me,decide_eq_true (.inl rfl)⟩))
    simp only [j,zoneOf,paid,Bool.not_true]
    decide
  have le := Growth.Completion.Restricted.Series.collect hist sep skip (arcs ts)
  rw [total,total,Rat.add_zero] at le
  exact le

omit [DecidableEq V] in
theorem paid_edges (legal : (zoneOf M A).Legal es) (I : Instance V) (x : V) :
    total (metric (focused I x M)) es = total (metric I) es := by
  apply congr_total
  intro e m
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (legal e m)
  change M e.1 at a
  change M e.2 at b
  simp [metric,focused,retract,a,b]

theorem back_to (I : Instance V) (x : V) (m : M y) (w : List V) :
    let J := focused I x M
    let ws := w.map (retract x M)
    length I x y ws ≤ length J x y w ∧ reward J x y w ≤ reward I x y ws := by
  intro J ws
  have keep (v : V) (pos : 0 < J.w v) :
      retract x M v = v ∧ J.w v = I.w v := by
    change 0 < (if M v then I.w v else 0) at pos
    split at pos
    · rename_i hv
      simp [J,focused,retract,hv]
    exact False.elim (Rat.lt_irrefl pos)
  have d := back_length (I:=I) (J:=J) (retract x M) (fun _ _ => Rat.le_refl) x y w
  have r := back_reward (I:=I) (J:=J) _ rfl keep x y w
  rw [retract_first,show retract x M y = y from if_pos m] at d r
  exact ⟨d,r⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
