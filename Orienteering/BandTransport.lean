import Orienteering.BandPrefix

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {W : Type} {J : Instance W} {b : W} {c : V → W}

def send (c : V → W) (e : V × V) := (c e.1,c e.2)

theorem Selection.transfer (sel : Selection I a R vs qs) (lim : Strip.Limited I a R vs)
    (same : ∀ u ∈ vs, ∀ v ∈ vs, J.d (c u) (c v) = I.d u v)
    (offset : ∀ u ∈ vs, ∀ v ∈ vs, J.d b (c v) - J.d b (c u) = I.d a v - I.d a u) :
    (∀ z ∈ qs.map (send c), J.d z.1 z.2 ≤ R) ∧
    Transport.Separated J b R (qs.map (send c)) ∧
    (∀ z ∈ qs.map (send c), Grid.bad J b z) ∧
    Transport.span J (qs.map (send c)) = Transport.span I qs := by
  induction qs with
  | nil => exact ⟨by simp,by simp [Transport.Separated],by simp,rfl⟩
  | cons e qs ih =>
    have m := sel.mem e (.head _)
    have bad := sel.bad e (.head _)
    obtain ⟨start,stop⟩ := ends_mem m
    have d := same _ start _ stop
    have p := offset _ start _ stop
    obtain ⟨sp,rest⟩ := List.pairwise_cons.mp sel.spaced
    have tail : Selection I a R vs qs :=
      ⟨fun _ h => sel.mem _ (.tail _ h),fun _ h => sel.bad _ (.tail _ h),rest⟩
    obtain ⟨le,h,back,eq⟩ := ih tail
    rw [List.map_cons]
    refine ⟨List.forall_mem_cons.mpr ⟨?_,le⟩, List.pairwise_cons.mpr ⟨?_,h⟩,
      List.forall_mem_cons.mpr ⟨?_,back⟩,?_⟩
    · exact d.symm ▸ (lim e m bad)
    · intro w mw
      obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mw
      have diff := offset _ (ends_mem (tail.mem f mf)).1 _ start
      have pre := sp f mf
      change J.d b (c f.1) + 3*R ≤ J.d b (c e.1)
      grind
    · change 2*(J.d b (c e.2) - J.d b (c e.1)) < J.d (c e.1) (c e.2)
      rw [p,d]
      exact bad
    unfold Transport.span at eq ⊢
    rw [total,total,eq]
    exact congrArg (fun w => w + _) d

end Orienteering.Discount.Carve.Band
