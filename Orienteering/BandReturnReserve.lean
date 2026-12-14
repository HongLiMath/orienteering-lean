import Orienteering.BandReturnPeak

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

def Reserved (I : Instance V) (a : V) (R : Rat) (vs ls : List V) (c : Rat) :=
  0 ≤ c ∧ (Strip.Hit I a R vs → Strip.Hit I a R ls ∨ R ≤ c)

theorem Reserved.more (h : Reserved I a R vs ls c) (xs : List V) :
    Reserved I a R vs (ls ++ xs) c := by
  refine ⟨h.1,fun t => ?_⟩
  rcases h.2 t with ⟨e,m,b,l⟩|enough
  · exact .inl ⟨e,(Strip.pairs_join ..).mpr (.inl m),b,l⟩
  exact .inr enough

/-- If a split at a record high would separate the two endpoints
of a maximum deviation, advance all the way to its second endpoint.
That deviation is now in the prefix for every later split. -/
theorem straddles (h : ¬ (Strip.Hit I a R (ls ++ rs) →
      Strip.Hit I a R ls ∨ Strip.Hit I a R rs)) :
    ∃ u ∈ ls, ∃ w ∈ rs, Grid.bad I a (u,w) ∧ I.d u w = R := by
  have yes : Strip.Hit I a R (ls ++ rs) := Classical.byContradiction
    (fun no => h (fun t => (no t).elim))
  obtain ⟨⟨u,w⟩,m,b,e⟩ := yes
  rcases (Strip.pairs_join ..).mp m with left|right|both
  · exact (h (fun _ => .inl ⟨_,left,b,e⟩)).elim
  · exact (h (fun _ => .inr ⟨_,right,b,e⟩)).elim
  exact ⟨u,both.1,w,both.2,b,e⟩

end Orienteering.Discount.Carve.Band.Returns
