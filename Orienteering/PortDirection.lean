import Orienteering.PortForest

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

def openArc (w : E → Rat) (e : E) : Bool := decide (w e ≠ 0 ∧ w e ≠ 1)
def boxed (es : List E) (w : E → Rat) := ∀ e ∈ es, 0 ≤ w e ∧ w e ≤ 1
def binary (es : List E) (w : E → Rat) := ∀ e ∈ es, w e = 0 ∨ w e = 1
def supported (es : List E) (w d : E → Rat) :=
  (∀ e ∈ es, d e ≠ 0 → openArc w e) ∧ ∃ e ∈ es, d e ≠ 0

def direction (ends : E → V × V) (es : List E) (w : E → Rat) :=
  (cycle ends (es.filter (openArc w))).map fun d e => if openArc w e then d e else 0

omit [DecidableEq E] in
theorem net_partition (ends : E → V × V) (es : List E) (w : E → Rat) (p : E → Bool) (x : V) :
    net ends es w x =
    net ends (es.filter p) w x + net ends (es.filter (fun e => !p e)) w x := by
  unfold net
  induction es with
  | nil => simp only [List.filter_nil,total]; grind
  | cons e es ih =>
    cases h : p e <;> simp only [total,List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true] <;> grind

omit [DecidableEq E] in
theorem net_restrict (ends : E → V × V) (es : List E) (w : E → Rat) (p : E → Bool) (x : V) :
    net ends es (fun e => if p e then w e else 0) x =
      net ends (es.filter p) w x := by
  unfold net
  induction es with
  | nil => rfl
  | cons e es ih => cases h : p e <;> simp [h,total,ih] <;> grind

theorem direction_sound (nd : es.Nodup) (h : direction ends es w = some d) :
    (∀ x, net ends es d x = 0) ∧ supported es w d := by
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bal,e,m,nz⟩ := cycle_sound (nd.sublist List.filter_sublist) hf
  obtain ⟨me,op⟩ := List.mem_filter.mp m
  refine ⟨fun x => (net_restrict ..).trans (bal x),?_,e,me,by simp [op,nz]⟩
  intro a _ neq
  dsimp only at neq
  split at neq
  · assumption
  contradiction

theorem direction_complete (miss : direction ends es w = none)
    (box : boxed es w) (bal : ∀ x, Whole (net ends es w x)) : binary es w := by
  have closed : ∀ e ∈ es.filter (fun e => !openArc w e), Whole (w e) := by
    intro e m
    by_cases h : w e = 0
    · rw [h]; exact .zero
    have eq : w e = 1 := by simpa [openArc,h] using (List.mem_filter.mp m).2
    rw [eq]; exact .one
  have ok : ∀ x, Whole (net ends (es.filter (openArc w)) w x) := by
    intro x
    have r := (bal x).sub (whole_net ends closed x)
    rw [net_partition ends es w (openArc w) x] at r
    generalize net ends (es.filter (openArc w)) w x = b at r ⊢
    generalize net ends (es.filter (fun e => !openArc w e)) w x = c at r
    rwa [show b+c-c = b by grind] at r
  have all := cycle_complete (Option.map_eq_none_iff.mp miss) ok
  intro e m
  obtain ⟨lo,hi⟩ := box e m
  cases h : openArc w e with
  | false => exact (closed e (List.mem_filter.mpr ⟨m,by simp [h]⟩)).unit lo hi
  | true => exact (all e (List.mem_filter.mpr ⟨m,h⟩)).unit lo hi

end Orienteering.Discount
