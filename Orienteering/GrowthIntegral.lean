import Orienteering.GrowthRates

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path
variable {rows : V → List (Atom V)} {xs : List V}

theorem integral_active (fs : List (Frame V)) (xs : List V) (es : Pairs V) :
    integral Period.active (fs.map (ordinaryTime xs es)) = prices fs (met (members xs)) := by
  unfold integral prices
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,total,total,ih,met_rate]
    rfl

theorem integral_edges (fs : List (Frame V)) (xs : List V) (es : Pairs V)
    (kept : ∀ e ∈ es, members xs e.1 ∧ members xs e.2) :
    integral Period.incidence (fs.map (ordinaryTime xs es)) = prices fs (fun D => count D es) := by
  unfold integral prices
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,total,total,ih,degree_rate _ _ _ _ kept]
    rfl

theorem integral_duration (fs : List (Frame V)) (xs : List V) (es : Pairs V) :
    total Period.duration (fs.map (ordinaryTime xs es)) = time fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,total,ih]
    rfl

theorem integral_unused (fs : List (Frame V)) (xs : List V) (es : Pairs V) :
    integral Period.discount (fs.map (ordinaryTime xs es)) = 0 ∧
    integral Period.allowance (fs.map (ordinaryTime xs es)) = 0 := by
  unfold integral
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    rw [List.map_cons,total,total,ih.1,ih.2]
    simp [ordinaryTime,Rat.zero_mul,Rat.add_zero]

theorem Ledger.met_eq (l : Ledger I A lam fs s rows) (F : Region V) :
    prices fs (met F) = priceOn I rows F := by
  rw [← l.measure,← pay_eq]
  apply congr_total
  intro d _
  simp only [met,paid]
  split <;> grind

def cost (I : Instance V) (es : Pairs V) := total (fun e => I.d e.1 e.2) es

theorem surviving_spec (fs : List (Frame V)) (xs : List V) :
    ∀ e ∈ surviving fs xs, members xs e.1 ∧ members xs e.2 ∧ (graph fs).edge e.1 e.2 := by
  rintro ⟨u,v⟩ m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  obtain ⟨c,d⟩ := of_decide_eq_true b
  exact ⟨c,d,.inl a⟩

theorem Ledger.degree_bound (l : Ledger I A lam fs s rows) (h : History I A lam fs s)
    (fixed : A x = true) (conn : Connected (graph fs) full full)
    (trace : Blocks h.hierarchy (graph fs) full (members xs))
    (stable : Stable h.hierarchy (graph fs) (members xs)) :
    cost I (surviving fs xs) + 2 * time fs ≤ 2 * priceOn I rows (members xs) := by
  have valid := h.ordinary_periods fixed conn trace
  have tree : Forest (graph fs) (members xs) := h.forest.restrict (fun _ _ => trivial)
  have bound := ordinary_integral tree stable _ valid
  have ⟨d,b⟩ := integral_unused fs xs (surviving fs xs)
  have edges := surviving_spec fs xs
  have hit : ∀ e ∈ surviving fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e m => ⟨(edges e m).1,(edges e m).2.1⟩
  have actual : ∀ e ∈ surviving fs xs, (graph fs).edge e.1 e.2 := fun e m => (edges e m).2.2
  rw [integral_active,l.met_eq,integral_duration,d,b,integral_edges _ _ _ hit,
    h.price_length actual,Rat.add_zero,Rat.add_zero] at bound
  exact bound

theorem Ledger.slack_nonneg (l : Ledger I A lam fs s rows) (h : History I A lam fs s)
    (x y : V) (zs : List V) : 0 ≤ slack I.d (I.vertices.flatMap rows) x y zs := by
  have a : 0 ≤ total (unpaid I.d (I.vertices.flatMap rows)) (steps x y zs) := by
    apply total_nonneg
    rintro ⟨u,v⟩ _
    rw [unpaid,l.load_eq]
    have := h.feasible u v
    dsimp only
    grind
  have b : 0 ≤ total (fun d => count d.cell (steps x y zs) * d.price -
      forced (vertices x y zs) x y d) (I.vertices.flatMap rows) := by
    apply total_nonneg
    intro d _
    have := mandatory x y zs d
    grind
  unfold slack
  grind

end Orienteering.Growth
