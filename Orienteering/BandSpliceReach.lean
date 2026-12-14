import Orienteering.BandSpliceSharp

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

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

variable {F G : Pairs V}

theorem edits_cover (J : Instance V) (A : V → Bool) (es ds : Pairs V) (u z : V) (vs : List V) :
    ∃ H, (H = es ++ (u,z)::ds ∨ ∃ F, (F,H) ∈ edits ds z es u vs) ∧
      ∀ w, (A w = true ∨ onPath (es ++ (u,z)::ds) w) ∨ w ∈ vs → A w = true ∨ onPath H w := by
  induction vs generalizing es u with
  | nil => exact ⟨_,.inl rfl,fun w h => h.resolve_right (List.not_mem_nil)⟩
  | cons v vs ih =>
    obtain ⟨H,occ,reach⟩ := ih (es ++ [(u,v)]) v
    have eq : es ++ [(u,v)] ++ (v,z)::ds = es ++ (u,v)::(v,z)::ds := by simp
    rw [eq] at occ reach
    refine ⟨H,.inr ?_,?_⟩
    · rcases occ with rfl|⟨F,m⟩
      · exact ⟨_,.head _⟩
      exact ⟨F,.tail _ m⟩
    intro w h
    apply reach
    rw [List.mem_cons] at h
    rw [(splice J A es ds u v z).pins]
    exact or_assoc.mpr h

theorem loop_cover (J : Instance V) (pin : A u) (H : Pairs V) (vs : List V) :
    ∃ G, (G = H ∨ ∃ F, (F,G) ∈ loop H u vs) ∧
      ∀ w, (A w = true ∨ onPath H w) ∨ w ∈ vs → A w = true ∨ onPath G w := by
  cases vs with
  | nil => exact ⟨_,.inl rfl,fun w h => h.resolve_right List.not_mem_nil⟩
  | cons v vs =>
    obtain ⟨G,occ,reach⟩ := edits_cover J A (H ++ [(u,v)]) [] u v vs
    refine ⟨G,.inr ?_,?_⟩
    · rcases occ with rfl|⟨F,m⟩
      · exact ⟨_,.head _⟩
      exact ⟨F,.tail _ m⟩
    intro w h
    apply reach
    change (A w = true ∨ onPath (extend H u v) w) ∨ w ∈ vs
    rw [(extend_insert J (.inl pin) v).pins]
    rw [List.mem_cons] at h
    exact or_assoc.mpr h

theorem loop_jump (fixed : A x) (pin : A u)
    (hist : History J A l fs s) (span : ∀ w, s.rep w = s.rep x)
    (low : value J (Growth.Completion.keep J H fs) < r)
    (high : r ≤ value J zs)
    (cover : ∀ w ∈ zs, (A w = true ∨ onPath H w) ∨ w ∈ vs) :
    ∃ p ∈ loop H u vs, crosses J fs r p := by
  obtain ⟨G,last,sub⟩ := loop_cover J pin H vs
  have reward : r ≤ value J (Growth.Completion.keep J G fs) := by
    refine Rat.le_trans high (value_mono J ?_)
    intro w mw
    exact (sub w (cover w mw)).elim (pruned hist G).fixed (pruned hist G).used
  rcases last with rfl|⟨F,m⟩
  · exact False.elim (Rat.not_le.mpr low reward)
  have ins : ∃ i j, Insert J A F G i j := by
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [loop,List.mem_cons] at m
      rcases m with eq|old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨u,v,extend_insert J (.inl pin) v⟩
      exact edit_ok J A old
  obtain ⟨i,j,mv⟩ := ins
  exact (loop_seq J pin H vs).jump hist fixed span low m
    (Rat.le_trans reward (mv.upper hist fixed span))

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
