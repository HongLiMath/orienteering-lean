import Orienteering.CarveProgress
import Orienteering.CarveObstructed

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

def retreat (I : Instance V) (a : V) (vs : List V) :=
  Strip.along (fun x y => descent (I.d a x) (I.d a y)) vs

theorem Obstructed.progress (ob : Obstructed I a R T vs) (nn : 0 ≤ R)
    (e : vs = (ys++[x])++xs) (fin : Strip.ends z (x::xs))
    (upper : ∀ w ∈ ys++[x], I.d a w ≤ H) :
    ∃ L, (∀ w ∈ x::xs, L ≤ I.d a w) ∧
      I.d a z - R ≤ potential T R H L (I.d a x) + 3*retreat I a (x::xs) := by
  induction xs generalizing ys x H with
  | nil =>
    have single := Strip.end_single fin
    subst z
    have hi := upper x (List.mem_append.mpr (.inr (.head _)))
    have cap := (paid_range T H nn).2
    refine ⟨I.d a x,fun w m => by rw [List.mem_singleton.mp m]; exact Rat.le_refl,?_⟩
    simp only [potential,retreat,Strip.along]
    grind
  | cons y xs ih =>
    let F := if H ≤ I.d a y then I.d a y else H
    have top : ∀ w ∈ (ys++[x])++[y], I.d a w ≤ F := by
      intro w m
      rcases List.mem_append.mp m with m|m
      · have h := upper w m
        unfold F
        split <;> grind
      rw [List.mem_singleton.mp m]
      unfold F
      split <;> grind
    have eq : vs = (ys++[x]++[y])++xs := by simp [e]
    obtain ⟨L,low,next⟩ := ih eq (Strip.end_cons fin) top
    let l := if I.d a x ≤ L then I.d a x else L
    have now : ∀ w ∈ x::y::xs, l ≤ I.d a w := by
      intro w m
      rcases List.mem_cons.mp m with rfl|m
      · unfold l
        split <;> grind
      have h := low w m
      unfold l
      split <;> grind
    have p : potential T R F L (I.d a y) ≤
        potential T R H l (I.d a x) + 3*descent (I.d a x) (I.d a y) :=
      step_progress nn (upper x (List.mem_append.mpr (.inr (.head _)))) (low y (.head _))
        (ob _ _ _ _ _ _ e upper low)
    refine ⟨l,now,?_⟩
    change I.d a z - R ≤ _ + 3*(descent (I.d a x) (I.d a y) + retreat I a (y::xs))
    grind

theorem descent_bound (nn : 0 ≤ R) (stuck : ¬ Separates I a R (route x y xs)) :
    I.d a y - I.d a x ≤ R + 3*retreat I a (route x y xs) := by
  obtain ⟨T,ob⟩ := obstruction stuck
  have upper : ∀ w ∈ []++[x], I.d a w ≤ I.d a x := by simp; exact Rat.le_refl
  obtain ⟨L,lo,last⟩ := ob.progress nn (xs:=xs++[y]) rfl (Strip.route_ends x y xs).2 upper
  have h := lo x (.head _)
  have paid := (paid_range T (I.d a x) nn).1
  unfold potential at last
  unfold route
  grind

end Orienteering.Discount.Carve.Scales
