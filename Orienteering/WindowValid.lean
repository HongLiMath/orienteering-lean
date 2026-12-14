import Orienteering.WindowChoice

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Window
open Batch Reserve
variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}
  {links zs : List (V × V)} {a l r u : V} {t g k rad D : Rat} {p B : Nat}
  {Z points : List V} {base : V → Bool} {rings : List (Ring V)}


theorem valid_flow (I : Instance V) (fs : List (Frame V))
    (term : Terminals A jobs links Z) (ok : good jobs sol) :
    Correct A fs Z jobs links (viaFlow I fs jobs links sol) := by
  refine ⟨?_,?_,List.filter_sublist,?_⟩
  · intro q m
    rcases List.mem_append.mp m with first | last
    · obtain ⟨j,k,h⟩ := List.mem_flatMap.mp first
      have pair := (ok j k).1
      have left : q.src ∈ (sol j).map Trip.src := List.mem_map.mpr ⟨q,h,rfl⟩
      rw [pair.froms] at left
      have right : q.dst ∈ j.qs.map Prod.snd := pair.tos.subset (List.mem_map.mpr ⟨q,h,rfl⟩)
      obtain ⟨e,me,l⟩ := List.mem_map.mp left
      obtain ⟨d,md,r⟩ := List.mem_map.mp right
      have mark : ∀ e ∈ j.qs, A e.1 ∧ A e.2 :=
        fun e ke => term.marked e (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,k,ke⟩)))
      exact ⟨l ▸ (mark e me).1,r ▸ (mark d md).2,(pair.paths _ h).1⟩
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp last
    obtain ⟨l,r⟩ := term.marked e (List.mem_append.mpr (.inr me))
    exact ⟨l,r,.cons (.nil _)⟩
  · intro v
    rw [flow_steps,baseline,total_append,total_append,ok.net]
  intro b m
  obtain ⟨_,touch,j,k,mb,_⟩ := Batch.claim_spec m
  constructor
  · rw [flow_steps]
    obtain ⟨e,h,yes⟩ := List.any_eq_true.mp touch
    exact List.any_eq_true.mpr ⟨e,List.mem_append.mpr (.inl h),yes⟩
  intro v mv y
  exact term.skip j k v mv (Zone.accepts_iff.mp (List.mem_filter.mp mb).2 v y).2.1

theorem valid_rings (term : Terminals A jobs links Z)
    (ok : ValidRings I A lam t g k rad base rings)
    (seen : avoidMarks Z fs rings) :
    Correct A fs Z jobs links (viaRings fs jobs links rings) := by
  refine ⟨?_,?_,List.filter_sublist,?_⟩
  · intro q m
    rcases List.mem_append.mp m with first | last
    · obtain ⟨e,h,rfl⟩ := List.mem_map.mp first
      obtain ⟨l,r⟩ := term.marked e h
      exact ⟨l,r,.cons (.nil _)⟩
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp last
    have v := ok.valid z h
    exact ⟨v.fixed,v.fixed,closed_trail _ v.left.2.1.path v.right.2.1.path⟩
  · intro v
    rw [ring_steps,total_append,ok.net,Rat.add_zero]
  intro b m
  obtain ⟨touch,off⟩ := seen b m
  obtain ⟨e,h,yes⟩ := List.any_eq_true.mp touch
  rw [ring_steps]
  exact ⟨List.any_eq_true.mpr ⟨e,List.mem_append.mpr (.inr h),yes⟩,off⟩


end Window

end Orienteering.Discount
