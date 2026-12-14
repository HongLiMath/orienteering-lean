import Orienteering.RefineReturn

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops


variable {zs : List (Node V n)}

theorem along_skip (I : Instance V) (x y : V) (xs : List V) :
    Strip.along I.d (x::xs) ≤ Strip.along I.d (x::y::xs) := by
  cases xs with
  | nil => simpa [Strip.along,Rat.add_zero] using I.nonneg x y
  | cons z zs =>
    have := I.triangle x y z
    simp only [Strip.along]
    grind

theorem along_sub (I : Instance V) (x : V) (h : xs.Sublist ys) :
    Strip.along I.d (x::xs) ≤ Strip.along I.d (x::ys) := by
  induction h generalizing x with
  | slnil => exact Rat.le_refl
  | cons y _ ih => exact Rat.le_trans (ih x) (along_skip I x y _)
  | cons₂ y _ ih =>
    have := ih y
    simp only [Strip.along]
    grind

theorem expand_cons (n : Nat) (x y : V) (ys : List V) :
    expand n x (y::ys) = (trail x y n n ++ [.inl y]) ++ expand n y ys := by
  rw [expand,List.append_assoc,List.singleton_append]

/-- Keep both endpoints of every sampled edge. The extra unit in the
second bound pays for its first endpoint when an earlier edge is skipped. -/
theorem endpoints (h : zs.Sublist (expand n x xs)) :
    ∃ ys, ys.Sublist xs ∧ ys.length ≤ 2*zs.length ∧ zs.Sublist (expand n x ys) ∧
      (ys.length + 1 ≤ 2*zs.length ∨ ∀ u, zs.Sublist (expand n u ys)) := by
  induction xs generalizing x zs with
  | nil =>
    have e : zs = [] := List.sublist_nil.mp h
    subst zs
    exact ⟨[],.slnil,Nat.zero_le _,.slnil,.inr (fun _ => .slnil)⟩
  | cons y xs ih =>
    rw [expand_cons] at h
    obtain ⟨pre,post,rfl,lp,rp⟩ := List.sublist_append_iff.mp h
    obtain ⟨ys,sub,sz,ready,bound⟩ := ih rp
    cases pre with
    | nil =>
      rw [List.nil_append]
      rcases bound with spare | free
      · have move (u) : post.Sublist (expand n u (y::ys)) := by
          rw [expand_cons]; exact List.sublist_append_of_sublist_right ready
        exact ⟨y::ys,sub.cons₂ y,spare,move x,.inr move⟩
      exact ⟨ys,sub.cons y,sz,free x,.inr free⟩
    | cons a pre =>
      refine ⟨y::ys,sub.cons₂ y,?_,?_,.inl ?_⟩
      · simp only [List.length_append,List.length_cons]; omega
      · rw [expand_cons]; exact lp.append ready
      simp only [List.length_append,List.length_cons]; omega

theorem original_sample (I : Instance V) (h : zs.Sublist (expand n x xs)) :
    ∃ ys, ys.Sublist xs ∧ ys.length ≤ 2*zs.length ∧
      Strip.along (subdivide I n).d (.inl x::zs) ≤ Strip.along I.d (x::ys) := by
  obtain ⟨ys,sub,sz,order,_⟩ := endpoints h
  refine ⟨ys,sub,sz,?_⟩
  rw [← expand_length I x ys n]
  exact along_sub _ _ order

end Orienteering.Refine
