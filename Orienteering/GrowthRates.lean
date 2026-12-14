import Orienteering.GrowthGroups

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path Classical
noncomputable section

variable {q : State V} {F : Region V} {es : Pairs V}
def met (F D : Region V) : Rat := if hits F D then 1 else 0

theorem period_groups (q : State V) (t : Rat) (F : Region V) (g : Region V → Rat)
    (miss : ∀ r, ¬ hits F (q.cell r) → g (q.cell r) = 0) :
    period q t g = total g (groups q F true) * t := by
  unfold period groups groupRoots
  generalize q.roots = rs
  induction rs with
  | nil => simp [total,Rat.zero_mul]
  | cons r rs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,iff_true,total,State.increase] at ih ⊢
    by_cases h : hits F (q.cell r)
    · by_cases a : q.active r <;>
        simp only [h,a,true_and,if_true,if_false,List.map_cons,total,Rat.add_mul,
          Rat.mul_zero,Rat.zero_add] at ih ⊢ <;> grind
    · simp only [h,false_and,if_false,miss r h,Rat.zero_mul,Rat.zero_add]
      exact ih

omit [DecidableEq V] in
theorem met_length {cs : Cells V} (all : ∀ D ∈ cs, hits F D) :
    total (met F) cs = (cs.length : Rat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,rest⟩ := List.forall_mem_cons.mp all
    rw [total,met,if_pos hc,ih rest,List.length_cons,Rat.natCast_add]
    grind

theorem met_rate (q : State V) (t : Rat) (F : Region V) :
    period q t (met F) = ((groups q F true).length : Rat) * t := by
  rw [period_groups _ _ F (met F) (by intro r no; exact if_neg no)]
  rw [met_length]
  intro C m
  obtain ⟨r,_,hit,_,rfl⟩ := in_groups.mp m
  exact hit

theorem count_degree (q : State V) (x : V) (es : Pairs V) :
    count (q.cell x) es = (deg (crossing q es) (q.cell x) : Rat) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    by_cases eq : q.rep u = q.rep v
    · simp only [count,total,indicator,State.cell] at ih ⊢
      simp only [crossing,List.filter_cons,decide_eq_true_eq,eq,ne_eq,not_true_eq_false,if_false,
        iff_self,if_true,Rat.zero_add]
      exact ih
    · change indicator (q.cell x) (u,v) + count (q.cell x) es = _
      rw [ih]
      simp only [deg,number,crossing,List.filter_cons,decide_eq_true_eq,if_pos eq,
        touches,State.cell,indicator]
      split <;> (try split) <;> (try simp only [List.length_cons,Rat.natCast_add]) <;> grind

omit [DecidableEq V] in
theorem missing_count (F : Region V) (D : Region V) (es : Pairs V)
    (kept : ∀ e ∈ es, F e.1 ∧ F e.2) (miss : ¬ hits F D) : count D es = 0 := by
  refine Eq.trans (congr_total es ?_) (sum_zero _)
  intro e m
  obtain ⟨a,b⟩ := kept _ m
  exact if_pos (iff_of_false (fun x => miss ⟨_,a,x⟩) (fun y => miss ⟨_,b,y⟩))

theorem total_degree (q : State V) (es : Pairs V) {cs : Cells V}
    (cells : ∀ D ∈ cs, ∃ r, D = q.cell r) :
    total (fun D => count D es) cs = (mass (crossing q es) cs : Rat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨r,rfl⟩,rest⟩ := List.forall_mem_cons.mp cells
    rw [total,count_degree,ih rest,mass,Rat.natCast_add]

theorem degree_rate (q : State V) (t : Rat) (F : Region V) (es : Pairs V)
    (kept : ∀ e ∈ es, F e.1 ∧ F e.2) :
    period q t (fun D => count D es) = (mass (crossing q es) (groups q F true) : Rat) * t := by
  rw [period_groups _ _ F _ (fun r => missing_count F (q.cell r) es kept)]
  rw [total_degree q es]
  intro C m
  obtain ⟨r,_,_,_,rfl⟩ := in_groups.mp m
  exact ⟨r,rfl⟩

theorem incidence_swap (s : State V) (t : Rat) (es : Pairs V) :
    period s t (fun D => count D es) =
      total (fun e => period s t (across e.1 e.2)) es := by
  unfold period
  rw [swap es s.roots (fun e r => across e.1 e.2 (s.cell r) * s.increase t r)]
  apply congr_total
  intro r _
  induction es with
  | nil => exact Rat.zero_mul _
  | cons e es ih =>
    change (indicator (s.cell r) e + count (s.cell r) es) * _ =
      indicator (s.cell r) e * _ + _
    rw [Rat.add_mul,ih]

theorem History.price_length (h : History I A lam fs s)
    (actual : ∀ e ∈ es, (graph fs).edge e.1 e.2) :
    prices fs (fun D => count D es) = total (fun e => I.d e.1 e.2) es := by
  unfold prices
  simp only [incidence_swap]
  rw [swap fs es (fun f e => period f.before f.move.1 (across e.1 e.2))]
  exact congr_total _ (fun e m => h.tight (actual e m))

end

end Orienteering.Growth
