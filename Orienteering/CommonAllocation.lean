import Orienteering.CommonLoss

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

def joint (fs : List (Frame V)) (s : State V) (gs : List (Frame V)) (q : State V) :=
  fun D => Block fs s D ∧ Block gs q D

def pieces (fs gs : List (Frame V)) (H : Region V → Prop) :=
  fun D => Piece fs H D ∨ Piece gs H D

/-- Any binary refinement containing the common blocks may be used in
the leaf proof. Only the common rule pieces are allowed as rules here. -/
theorem allocation_on {μ ν : Rat} {ts : List (Frame V)} {t : State V}
    {vs : V → List (Atom V)}
    (hf : History I A l fs s) (hg : History I A r gs q)
    (lf : Ledger I A l fs s us) (lg : Ledger I A r gs q ws)
    (k : Ledger I A ν ts t vs)
    (common : ∀ C, H C ↔ Block fs s C ∧ Block gs q C)
    (blocks : ∀ D, H D → T.block D)
    (rules : ∀ D, T.rule D → pieces fs gs H D)
    (fixed : A x = true) (incl : ∀ z, A z = true → X z)
    (low : μ ≤ l) (high : μ ≤ r) (mesh : 0 ≤ η) (pos : 0 ≤ ε)
    (cap : ∀ z, A z = false → total Atom.price (vs z) ≤ μ * I.w z + η)
    (near : ∀ g, Weights g → Dist (prices fs g) (prices gs g) ε)
    (fromF : ∀ g, Weights g → prices fs g ≤ prices ts g + ε)
    (fromG : ∀ g, Weights g → prices gs g ≤ prices ts g + ε) :
    Allocation I T X (sharedRows H vs) μ (((I.vertices.length + 1 : Nat) : Rat)*η + 2*ε) := by
  have lossF := lost_bound lf lg common near
  have lossG := lost_bound lg lf (H := H)
    (fun C => (common C).trans and_comm) (fun g a => ⟨(near g a).2,(near g a).1⟩)
  have lower := Rat.mul_nonneg (Rat.natCast_nonneg (a := I.vertices.length)) mesh
  have rate : ((I.vertices.length + 1 : Nat) : Rat) * η = (I.vertices.length : Rat)*η + η := by
    rw [Rat.natCast_add,Rat.add_mul]; grind
  constructor
  · rw [rate]; grind
  · intro z d e
    obtain ⟨m,a⟩ := List.mem_filter.mp e
    exact ⟨blocks _ (of_decide_eq_true a),(k.valid z d m).2⟩
  · intro z out
    have no : A z = false := by have := incl z; grind
    have le := Rat.le_trans (retained_le H vs z) (cap z no)
    rw [rate]
    grind
  intro D d
  left
  intro z dz
  refine ⟨μ * I.w z + η,by grind,?_,?_⟩
  · have no : A z = false := by
      rcases rules D d with p | p
      · exact piece_avoids lf p dz
      exact piece_avoids lg p dz
    exact Rat.le_trans (retained_le H vs z) (cap z no)
  · rw [rate]
    have charge : μ * I.w z + η - total (internal D) (sharedRows H vs z) ≤
        (I.vertices.length : Rat) * η + 2 * ε := by
      rcases rules D d with p | p
      · exact transfer_piece hf lf k fixed (fun C a => ((common C).mp a).1)
          low mesh cap lossF fromF p dz
      exact transfer_piece hg lg k fixed (fun C a => ((common C).mp a).2)
        high mesh cap lossG fromG p dz
    grind

/-- Both sets of rows work for the same multiplier and the same
pruning rules, including the rules inherited from the other record. -/
theorem both_allocations (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (diam : ∀ z, I.d x z ≤ limit) (incl : ∀ z, A z = true → X z)
    (lf : Ledger I A l (run I A l).periods (run I A l).last us)
    (lg : Ledger I A r (run I A r).periods (run I A r).last ws)
    (common : H = joint (run I A l).periods (run I A l).last (run I A r).periods (run I A r).last)
    (blocks : ∀ D, H D → T.block D)
    (rules : ∀ D, T.rule D → pieces (run I A l).periods (run I A r).periods H D) :
    let fee := ((I.vertices.length + 1 : Nat) : Rat)*η + 4 * error I.vertices.length η
    Allocation I T X (sharedRows H us) l fee ∧ Allocation I T X (sharedRows H ws) l fee := by
  have gap := local_gap here pair
  have hf := (record I A gap.low).1
  have hg := (record I A (Rat.le_trans gap.low gap.order)).1
  have close := fun g (w : Weights g) => endpoint_prices here pair fixed mesh
    (fun z => Rat.le_trans (diam z) cover) w
  have pos : 0 ≤ 2 * error I.vertices.length η := by have := error_pos I.vertices.length mesh; grind
  have eq : 4 * error I.vertices.length η = 2 * (2 * error I.vertices.length η) := by grind
  subst H
  dsimp only
  rw [eq]
  constructor
  · apply allocation_on hf hg lf lg lf (fun _ => Iff.rfl) blocks rules fixed incl
      Rat.le_refl gap.order mesh pos _ close (fun _ _ => by grind) (fun g w => (close g w).2)
    intro z no
    have := lf.cap z no
    grind
  exact allocation_on hf hg lf lg lg (fun _ => Iff.rfl) blocks rules fixed incl
    Rat.le_refl gap.order mesh pos
    (cap_earlier hg lg (capped here pair mesh cover) (hg.deadline fixed diam)) close
    (fun g w => (close g w).1) (fun _ _ => by grind)

end

end Orienteering.Growth.Param
