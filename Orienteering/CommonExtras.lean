import Orienteering.CommonPrune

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

/-- An optional mask can be removed during the change of rule sets. -/
structure Extra (I : Instance V) (A : V → Bool) (fs : List (Frame V)) (s : State V)
    (rows : V → List (Atom V)) (μ η fee : Rat) (D : Region V) : Prop where
  block : Block fs s D
  finite : ∀ z, D z → A z = false
  paid : ∀ z, D z → μ * I.w z + η - total (internal D) (rows z) ≤ fee

def charge (n : Nat) (η : Rat) := ((n+1 : Nat) : Rat)*η + 4 * error n η

theorem charge_ge (n : Nat) (mesh : 0 ≤ η) : η ≤ charge n η := by
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) mesh
  have ep := error_pos n mesh
  rw [charge,Rat.natCast_add,Rat.add_mul]
  grind

omit [DecidableEq V] in
theorem shared_internal (H : Region V → Prop) (ws : V → List (Atom V)) (v : V) (D : Region V) :
    total (internal D) (sharedRows H ws v) ≤ total (internal D) (ws v) := by
  unfold sharedRows
  induction ws v with
  | nil => exact Rat.le_refl
  | cons a ds ih =>
    have nn : 0 ≤ internal D a := by
      unfold internal
      split
      · exact a.nonneg
      exact Rat.le_refl
    rw [total,List.filter_cons]
    split <;> (try rw [total]) <;> grind

theorem extra_piece (hf : History I A l fs s) (hg : History I A r gs q)
    (lf : Ledger I A l fs s us) (lg : Ledger I A r gs q ws)
    (fixed : A x = true) (adj : Adjacent I l r limit η) (deadline : time gs ≤ limit)
    (near : ∀ g, Weights g → Dist (prices fs g) (prices gs g) (2 * error I.vertices.length η))
    (piece : pieces gs fs (joint gs q fs s) D) :
    Extra I A gs q ws l η (charge I.vertices.length η) D := by
  let H := joint gs q fs s
  have eq : ∀ C, H C ↔ Block fs s C ∧ Block gs q C := fun _ => and_comm
  have viaF := lost_bound lf lg eq near
  have viaG := lost_bound lg lf (H := H) (fun _ => Iff.rfl)
    (fun g a => ⟨(near g a).2,(near g a).1⟩)
  have cap := cap_earlier hg lg adj deadline
  have mesh := adj.tolerance
  have pos := error_pos I.vertices.length mesh
  refine ⟨(piece_member piece).1,?_,?_⟩
  · intro z dz
    rcases piece with p | p
    · exact piece_avoids lg p dz
    exact piece_avoids lf p dz
  intro z dz
  have bound : l * I.w z + η - total (internal D) (sharedRows H ws z) ≤
      (I.vertices.length : Rat)*η + 2*(2 * error I.vertices.length η) := by
    rcases piece with p | p
    · exact transfer_piece hg lg lg fixed (fun _ d => d.1) adj.order mesh cap viaG
        (fun _ _ => by grind) p dz
    exact transfer_piece hf lf lg fixed (fun _ d => d.2) Rat.le_refl mesh cap viaF
      (fun g a => (near g a).1) p dz
  have := shared_internal H ws z D
  rw [charge,Rat.natCast_add,Rat.add_mul]
  grind

theorem extras_at_grid (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (diam : ∀ z, I.d x z ≤ limit)
    (lg : Ledger I A r (run I A r).periods (run I A r).last ws) :
    let f := run I A l
    let g := run I A r
    ∀ p ∈ commonRules I g.periods g.last f.periods f.last,
      Extra I A g.periods g.last ws l η (charge I.vertices.length η) (accepts p) := by
  have gap := local_gap here pair
  have hf := (record I A gap.low).1
  have hg := (record I A (Rat.le_trans gap.low gap.order)).1
  obtain ⟨us,lf⟩ := hf.ledger
  dsimp only
  intro p m
  exact extra_piece hf hg lf lg fixed (capped here pair mesh cover)
    (hg.deadline fixed diam) (fun _ w =>
      endpoint_prices here pair fixed mesh (fun z => Rat.le_trans (diam z) cover) w)
    ((commonRules_ok hg hf _).mpr ⟨p,m,rfl⟩)

end

end Orienteering.Growth.Param
