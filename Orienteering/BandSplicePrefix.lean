import Orienteering.BandSplicePair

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

/-- A uniform bound over all crossing locations can leave out the last
insertion. At a singleton jump this makes the uniform bound zero. -/
def prior (J : Instance V) (u : V) (vs : List V) := detour J u vs.dropLast

omit [DecidableEq V] in
theorem edits_snoc (es ds : Pairs V) (u z v : V) (vs : List V)
    (m : (H,H') ∈ edits ds z es u (vs ++ [v])) :
    (H,H') ∈ edits ds z es u vs ∨
      total (metric J) H = total (metric J) (es ++ (u,z)::ds) + excess J u z vs := by
  induction vs generalizing es u with
  | nil =>
    simp only [List.nil_append,edits,List.mem_singleton] at m
    have eq := (Prod.mk.inj m).1
    right
    rw [eq,excess,length]
    grind
  | cons w vs ih =>
    rw [List.cons_append,edits,List.mem_cons] at m
    rcases m with a|a
    · exact .inl (by rw [edits,List.mem_cons]; exact .inl a)
    rcases ih (es ++ [(u,w)]) w a with old|endpt
    · exact .inl (by rw [edits,List.mem_cons]; exact .inr old)
    right
    rw [endpt]
    simp only [total_append,total,metric,excess,length]
    grind

theorem edit_credit (hist : History J A lam fs s)
    (paths : Anchored J A (es ++ (u,z)::ds) anchors) (m : (H,H') ∈ edits ds z es u vs) :
    prices fs (unit (es ++ (u,z)::ds) anchors) ≤ prices fs (unit H anchors) := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with a|a
    · rw [← (Prod.mk.inj a).1]; exact Rat.le_refl
    have eq : es ++ [(u,v)] ++ (v,z)::ds = es ++ (u,v)::(v,z)::ds := by simp
    have next := ih (by rw [eq]; exact splice_anchored paths v) a
    rw [eq] at next
    exact Rat.le_trans ((splice J A es ds u v z).price hist paths) next

theorem prior_le (hist : History J A lam fs s) (paths : Anchored J A H anchors)
    (base : A u) (rep : ∃ a ∈ anchors, A a ∧ (seed J H).name u = (seed J H).name a)
    {F G : Pairs V} (m : (F,G) ∈ loop H u vs) :
    charge J fs anchors F - charge J fs anchors H ≤ prior J u vs := by
  rcases List.eq_nil_or_concat vs with rfl|⟨vs,v,rfl⟩
  · contradiction
  · rw [List.concat_eq_append] at m ⊢
    rw [prior,List.dropLast_concat]
    cases vs with
    | nil =>
      simp only [List.nil_append,loop,edits,List.mem_singleton] at m
      rw [(Prod.mk.inj m).1,detour]
      grind
    | cons w ws =>
      rw [List.cons_append,loop,List.mem_cons] at m
      rcases m with a|a
      · have h := loop_charge (vs:=w::ws) hist paths base rep
          (show (F,G) ∈ loop H u (w::ws) from by rw [loop,List.mem_cons]; exact .inl a)
        grind
      rcases edits_snoc (J:=J) _ _ _ _ _ _ a with old|last
      · have h := loop_charge (vs:=w::ws) hist paths base rep (.tail _ old)
        grind
      have h := edit_credit hist (es:=H ++ [(u,w)]) (ds:=[]) (u:=u) (z:=w)
        (extend_anchored paths rep (.inl base) w) a
      have t := (extend_insert (H:=H) J (.inl base) w).price hist paths
      have le := Rat.le_trans t h
      simp only [total_append,total,metric,excess,Rat.add_zero] at last
      rw [detour]
      unfold charge
      grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
