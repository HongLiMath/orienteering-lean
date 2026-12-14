import Orienteering.TruncationCost

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}

open DP
variable {η ε : Rat} {us : V → List (Atom V)} {M Z : Region V}

variable {vs₀ : List V} {K : Region V} {μ fee : Rat}


def localScore (I : Instance V) (f : Wood V) (ps : List (V → Bool)) (xs : List V) :=
  value I (survivors f ps xs)

omit [DecidableEq V] in
theorem induced_conn {E : Prune.Graph V} (c : Connected E full B) : Connected E B full := by
  intro C i j bi _ bj _ hi hj
  obtain ⟨u,v,⟨_,_,cu,cv,e⟩,bu,bv⟩ := c C i j trivial bi trivial bj hi hj
  exact ⟨u,v,⟨bu,bv,cu,cv,e⟩,trivial,trivial⟩

omit [DecidableEq V] in
theorem restricted (b : T.block B)
    (c : ∀ ⦃D⦄, T.block D → Connected E full D) : Compatible T E B :=
  fun _ _ _ d _ => inside_connected b d (c b) (c d)

theorem localScore_eq (I : Instance V) (f : Wood V) (ps : List (V → Bool)) (xs : List V) :
    localScore I f ps xs = rewardSet I (members (survivors f ps xs)) := Strip.same_value I _

theorem local_agree (I : Instance V) (rules : Describes T ps)
    (safe : Safe T v) (root : members xs v) (c : Connected f.graph full (members xs))
    (eq : f.graph = w.graph) : localScore I f ps xs = localScore I w ps xs := by
  obtain ⟨p,k⟩ := survivors_ok f xs rules
  obtain ⟨r,t⟩ := survivors_ok w xs rules
  rw [← eq] at r t
  rw [localScore_eq,localScore_eq,p.unique r (induced_conn c) root safe k t]

theorem local_missing (I : Instance V) (rules : Describes T ps) (safe : Safe T v)
    (root : members xs v) (c : Connected f.graph full (members xs))
    (a : Tree f) (mv : Move f w b u z)
    (rise : localScore I f ps xs < localScore I w ps xs) : ¬ f.graph.edge u z := by
  intro uz
  have sub : ∀ ⦃i j⦄, w.graph.edge i j → f.graph.edge i j := by
    intro i j e
    rcases mv.only e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact old
    · exact uz
    exact f.graph.symm uz
  have eq := local_agree I rules safe root c (a.unique mv.tree I sub)
  exact Rat.not_le.mpr rise (by rw [eq]; exact Rat.le_refl)

theorem local_order (I : Instance V) (h : Lists T bs ps) (safe : Safe T v)
    (root : members xs v) (a : Tree f) (mv : Move f w b u z)
    (c : Connected f.graph full (members xs)) (e : Connected w.graph full (members xs))
    (blocks : Compatible T f.graph (members xs))
    (rise : localScore I f ps xs < localScore I w ps xs) :
    let M := members (augmentedSet f ps xs u z)
    let g := (exchangePlan I f bs ps xs u z).1
    let vs := (exchangePlan I f bs ps xs u z).2
    Blocks T f.graph (members xs) M ∧ Prune.Sub (members (survivors w ps xs)) M ∧
      (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph u z).edge i j) ∧
      Connected g.graph M full ∧
      Order (Charged T f.graph g.graph M) M (members (survivors f ps xs)) vs := by
  obtain ⟨small,ks⟩ := survivors_ok f xs h.2
  obtain ⟨large,ls⟩ := survivors_ok w xs h.2
  obtain ⟨aug,ms⟩ := survivors_ok (augment f u z) xs h.2
  rw [augment_graph] at aug ms
  have lm := aug.preserve large.sub (large.root safe root) safe (large.connected (induced_conn e)) ls
    (fun _ _ _ _ edge => mv.only edge)
  rw [localScore_eq,localScore_eq] at rise
  have strict : ¬ Prune.Sub (members (survivors w ps xs)) (members (survivors f ps xs)) :=
    fun t => Rat.not_le.mpr rise (rewardSet_mono I t)
  have ne : members (augmentedSet f ps xs u z) ≠ members (survivors f ps xs) := by
    intro eq
    rw [← eq] at strict
    exact strict lm
  obtain ⟨mu,mz⟩ := link_survives safe root (induced_conn c) small ks aug ms ne
  have go := exchange_order (f := f) (b := w) (x := u) (y := z) I h safe root
    (a.acyclic.restrict (fun _ _ => trivial)) (induced_conn c) blocks (induced_conn e)
    (fun _ _ _ _ edge => mv.only edge) strict
  exact ⟨aug.keep_link mu mz,go.2.1,go.2.2.1,go.2.2.2.2⟩

end Wood

end Orienteering.Growth.Param
