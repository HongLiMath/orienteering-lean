import Orienteering.BlockNesting

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


theorem skip_zero {U : Type} {xs : List U} (p : U → Bool) (g : U → Rat)
    (zero : ∀ x ∈ xs, ¬p x → g x = 0) : total g xs = total g (xs.filter p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := List.forall_mem_cons.mp zero
    rw [total,ih tail,List.filter_cons]
    split
    · rfl
    next h => rw [ha h,Rat.zero_add]

theorem skip_nonneg {U : Type} {xs : List U} (p : U → Bool) (g : U → Rat)
    (pos : ∀ x ∈ xs, 0 ≤ g x) : total g (xs.filter p) ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := List.forall_mem_cons.mp pos
    have := ih tail
    rw [total,List.filter_cons]
    split
    · rw [total]; grind
    grind

theorem Nesting.next (h : Nesting all bs top) (lam : Nested all) (m : r ∈ bs)
    (I : Instance V) : Nesting all (bs.filter (keep I r)) (outer I top r) := by
  refine ⟨fun _ k => h.live (List.mem_filter.mp k).1,?_,h.outer_flat m I,?_,?_,?_⟩
  · intro b k
    rcases List.mem_cons.mp k with rfl | k
    · exact h.live m
    exact h.old (List.mem_filter.mp k).1
  · apply List.nodup_cons.mpr
    exact ⟨fun k => keep_iff.mp (List.mem_filter.mp k).2 (fun _ a => a),
      h.once.sublist List.filter_sublist⟩
  · intro b mb c mc
    obtain ⟨cm,ck⟩ := List.mem_filter.mp mc
    rcases List.mem_cons.mp mb with rfl | mb
    · rcases lam _ (h.live m) _ (h.live cm) with s | t | u
      · exact .inl s
      · exact False.elim (keep_iff.mp ck t)
      exact .inr u
    exact h.compatible _ (List.mem_filter.mp mb).1 _ cm
  intro z hz
  refine (h.saved z ?_).trans (skip_zero _ _ ?_)
  · intro b mb c mc sub
    obtain ⟨a,ma,inc⟩ := Nesting.contains r I mc
    exact hz b mb a ma (sub.trans inc)
  · intro b mb no
    exact hz b (h.live mb) r List.mem_cons_self (by rw [keep_iff] at no; exact Classical.byContradiction no)

theorem keep_length (m : r ∈ bs) (I : Instance V) :
    (bs.filter (keep I r)).length < bs.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨r,m,fun h => keep_iff.mp h (fun _ k => k)⟩

theorem Nested.no_cut (lam : Nested all) (m : r ∈ all) (mb : b ∈ all)
    (k : keep I r b) (mx : r.mask x) (my : r.mask y) : b.mask x = b.mask y := by
  rcases lam _ m _ mb with inc | bad | sep
  · exact (inc _ mx).trans (inc _ my).symm
  · exact False.elim (keep_iff.mp k bad)
  have := sep _ mx
  have := sep _ my
  grind

end Orienteering.Discount
