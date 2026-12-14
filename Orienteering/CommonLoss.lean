import Orienteering.CommonPiece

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

omit [DecidableEq V] in
theorem flat_fee (xs : List V) (t : Rat) : total (fun _ => t) xs = (xs.length : Rat) * t := by
  induction xs with
  | nil => simp [total,Rat.zero_mul]
  | cons v xs ih =>
    rw [total,ih,List.length_cons,Rat.natCast_add]
    grind

/-- The loss of any one vertex is bounded by the sum of the nonnegative
losses within D. In that sum the error for omitted prices is paid once. -/
theorem transfer_piece {μ : Rat}
    (h : History I A lam fs s) (l : Ledger I A lam fs s us) (k : Ledger I A r gs q ws)
    (fixed : A x = true) (sub : ∀ C, H C → Block fs s C)
    (low : μ ≤ lam) (mesh : 0 ≤ η)
    (cap : ∀ z, A z = false → total Atom.price (ws z) ≤ μ * I.w z + η)
    (loss : total (measured (lost H) us) I.vertices ≤ ε)
    (close : ∀ g, Weights g → prices fs g ≤ prices gs g + ε)
    (p : Piece fs H D) (dv : D v) :
    μ * I.w v + η - total (internal D) (sharedRows H ws v) ≤
      (I.vertices.length : Rat) * η + 2 * ε := by
  let guard (z : V) := if D z then μ * I.w z + η else 0
  let debit (z : V) := guard z - measured (Inside H D) ws z
  have nn : ∀ z ∈ I.vertices, 0 ≤ debit z := by
    intro z _
    by_cases dz : D z
    · have le := Rat.le_trans (measured_le H D ws z) (cap z (piece_avoids l p dz))
      simp only [debit,guard,if_pos dz]
      grind
    simp only [debit,guard,if_neg dz,outside_zero (H := H) k dz]
    grind
  have prior (z : V) (_ : z ∈ I.vertices) :
      guard z ≤ measured (Inside H D) us z + measured (lost H) us z + η := by
    by_cases dz : D z
    · have pay := piece_paid h l fixed sub p dz
      have le := Rat.mul_le_mul_of_nonneg_right low (I.positive z)
      simp only [guard,if_pos dz]
      grind
    have := measured_pos (Inside H D) us z
    have := measured_pos (lost H) us z
    simp only [guard,if_neg dz]
    grind
  have all := Prune.Path.compare_sum _ _ _ prior
  rw [Prune.Path.add_sum,Prune.Path.add_sum,flat_fee,measured_sum l] at all
  have one := one_le _ nn (I.complete v)
  change guard v - measured (Inside H D) ws v ≤
    total (fun z => guard z - measured (Inside H D) ws z) I.vertices at one
  rw [sum_sub,measured_sum k,measured_eq] at one
  have price := close _ (weight_ok (piece_proper l p fixed))
  simp only [guard,if_pos dv] at one all
  grind

theorem cap_earlier (h : History I A r gs q) (k : Ledger I A r gs q ws)
    (adj : Adjacent I l r limit η) (deadline : time gs ≤ limit) (v : V) (av : A v = false) :
    total Atom.price (ws v) ≤ l * I.w v + η := by
  have small := Rat.le_trans (k.row_time h v) deadline
  have bound := k.cap v av
  have diff := adj.close v
  unfold Growth.cap at diff
  split at diff <;> split at diff <;> grind

end

end Orienteering.Growth.Param
