import Orienteering.BandReturnReserve

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

theorem advance (blocked : ¬ Scales.CanSeparate I a R ((ls++[x]) ++ y::rs))
    (top : ∀ v ∈ ls++[x], I.d a v ≤ I.d a z)
    (saved : Reserved I a R ((ls++[x]) ++ y::rs) (ls++[x]) c) :
    ∃ mid w post d, y::rs = mid ++ w::post ∧
    Reserved I a R ((ls++[x]) ++ y::rs) ((ls++[x]) ++ (mid++[w])) d ∧
    d ≤ c ∧ ∀ p, I.d a y ≤ I.d a p → I.d a w ≤ I.d a p →
      4*I.d a w+d ≤ 2*I.d a z+2*I.d a p+c := by
  by_cases high : I.d a z < I.d a y
  · by_cases drop : ∃ w ∈ y::rs, Strip.leftOf I a z y w
    · obtain ⟨w,m,lo⟩ := drop
      obtain ⟨mid,post,eq⟩ := List.append_of_mem m
      refine ⟨mid,w,post,c,eq,saved.more _,Rat.le_refl,?_⟩
      unfold Strip.leftOf at lo
      intro p y₁ _
      grind
    have left : ∀ v ∈ ls++[x], Strip.leftOf I a z y v := by
      intro v m
      have t := top v m
      unfold Strip.leftOf
      grind
    have right : ∀ v ∈ y::rs, ¬ Strip.leftOf I a z y v :=
      fun v m e => drop ⟨v,m,e⟩
    have no : ¬ (Strip.Hit I a R ((ls++[x]) ++ y::rs) →
        Strip.Hit I a R (ls++[x]) ∨ Strip.Hit I a R (y::rs)) :=
      fun h => blocked ⟨ls,x,y,rs,z,rfl,left,right,h⟩
    obtain ⟨u,mu,w,mw,b,e⟩ := straddles no
    obtain ⟨mid,post,eq⟩ := List.append_of_mem mw
    have full : Strip.Hit I a R ((ls++[x]) ++ y::rs) :=
      ⟨(u,w),(Strip.pairs_join ..).mpr (.inr (.inr ⟨mu,mw⟩)),b,e⟩
    have cost := (saved.2 full).resolve_left (fun h => no (fun _ => .inl h))
    have ready : Strip.Hit I a R ((ls++[x]) ++ (mid++[w])) :=
      ⟨(u,w),(Strip.pairs_join ..).mpr (.inr (.inr
        ⟨mu,List.mem_append.mpr (.inr (.head _))⟩)),b,e⟩
    refine ⟨mid,w,post,0,eq,⟨Rat.le_refl,fun _ => .inl ready⟩,saved.1,?_⟩
    intro p _ t
    have l := top u mu
    change 2*(I.d a w - I.d a u) < I.d u w at b
    grind
  refine ⟨[],y,rs,c,rfl,saved.more _,Rat.le_refl,?_⟩
  intro p t _
  grind

end Orienteering.Discount.Carve.Band.Returns
