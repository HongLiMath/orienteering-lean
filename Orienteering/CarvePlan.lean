import Orienteering.CarveLight
import Orienteering.RefineBound

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


/-- Only three lists of bounded length are guessed. A set of anchors
can be shared by several windows and is supplied later. -/
structure Plan (V : Type) where
  starts : List V
  keep : List (V × V)
  links : List (V × V)

def Plan.pins (b : Plan V) :=
  b.starts ++ ((b.keep++b.links).map Prod.fst ++ (b.keep++b.links).map Prod.snd)

def Plan.groups (b : Plan V) (I : Instance V) (g : Rat) (D L : Nat) (Z : List V) :=
  jobs I g Z b.keep (pack I (10*g) D L b.starts.length b.starts)

def proposals (I : Instance V) (M : Nat) :=
  let lists := words (Refine.pairsOf I.vertices I.vertices) M
  (words I.vertices M).flatMap fun vs =>
    lists.flatMap fun ks => lists.map fun ls => Plan.mk vs ks ls

omit [DecidableEq V] in
theorem proposed (I : Instance V) (M : Nat) {b : Plan V} (len : b.starts.length ≤ M)
    (size : b.keep.length + b.links.length ≤ b.starts.length) :
    b ∈ proposals I M := by
  have all : ∀ e : V × V, e ∈ Refine.pairsOf I.vertices I.vertices := by
    rintro ⟨u,v⟩; exact Refine.pairs_mem.mpr ⟨I.complete u,I.complete v⟩
  exact List.mem_flatMap.mpr ⟨b.starts,word_mem _ _ _ I.complete len,
    List.mem_flatMap.mpr ⟨b.keep,word_mem _ _ _ all (by omega),
      List.mem_map.mpr ⟨b.links,word_mem _ _ _ all (by omega),rfl⟩⟩⟩

def propose (ts us : List (Trip V)) (links : List (V × V)) : Plan V :=
  ⟨ts.map Trip.src,us.map edge,links⟩

theorem propose_groups (ts us : List (Trip V)) (es : List (V × V)) (I : Instance V)
    (g : Rat) (D L : Nat) (Z : List V) :
    (propose ts us es).groups I g D L Z =
      jobs I g Z (us.map edge) (pack I (10*g) D L ts.length (ts.map Trip.src)) := by
  simp only [propose,Plan.groups,List.length_map]

omit [DecidableEq V] in
theorem Plan.endpoints {b : Plan V} (h : b.pins ⊆ Z) {e : V × V} (m : e ∈ b.keep++b.links) :
    e.1 ∈ Z ∧ e.2 ∈ Z :=
  ⟨h (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))))),
   h (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩)))))⟩

omit [DecidableEq V] in
theorem propose_tag (h : (propose ts us es).pins ⊆ Z) : Tagged Z us := by
  intro t mt
  exact Plan.endpoints h (e := edge t)
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mt,rfl⟩)))

theorem Selected.on_path (s : Selected I g r D K m cs ts us es) (tag : Tagged xs ts) :
    (propose ts us es).pins ⊆ xs := by
  have ends : ∀ e ∈ us.map edge ++ es, e.1 ∈ xs ∧ e.2 ∈ xs := by
    intro e me
    rcases List.mem_append.mp me with l|r
    · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp l
      exact tag _ (s.sub.subset mt)
    obtain ⟨⟨t,mt,lt⟩,u,mu,ru⟩ := s.links e r
    rw [← lt,← ru]
    exact ⟨(tag _ mt).1,(tag _ mu).2⟩
  intro v m
  simp only [Plan.pins,propose,List.mem_append,List.mem_map] at m
  rcases m with ⟨t,mt,rfl⟩|⟨e,me,rfl⟩|⟨e,me,rfl⟩
  · exact (tag _ mt).1
  · exact (ends _ (List.mem_append.mpr (me.imp_left List.mem_map.mpr))).1
  exact (ends _ (List.mem_append.mpr (me.imp_left List.mem_map.mpr))).2

end Orienteering.Discount.Carve
