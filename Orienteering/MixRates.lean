import Orienteering.MixLate

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


theorem early_rate (hist : History I A lam fs s) (fixed : A x = true) (m : d ∈ fs)
    (p : Split J d.before (members xs) rest) (h : Step I A H f g xs)
    (align : Aligned I H d.before f) (paths : Anchored I A H anchors)
    (keep : ∀ D, J D → Closed H D → Connected f.graph full D)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D)
    (pt : Point T f.graph g.graph M (members xs) S v) :
    period d.before d.move.1 (fun D => count D (paid I H g xs)) +
      2*period d.before d.move.1 (onChain S v) + 2*period d.before d.move.1 (unit H anchors) ≤
      2*period d.before d.move.1 (met (members xs)) + 2*d.move.1 := by
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,h.used used,mem⟩
  have a := hist.snapshot m
  have deg := early_degree hist fixed m p h align paths keep rules pt
  dsimp only at deg
  have ub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr deg) a.delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  rw [period_groups _ _ (members xs) _ (fun r => missing_count _ (d.before.cell r) _ (kept I H g xs)),
    mass_exits (combined p H).2 (fun _ e => List.mem_append.mpr (.inl e)) (paid I H g xs),
    chain_rate a.sound _ pt.live,met_rate,period_groups _ _ (members xs) _ miss]
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind

theorem sub_rate (q : State V) (nn : 0 ≤ t) (I : Instance V) (H : Pairs V) (g : Wood V)
    (xs : List V) :
    period q t (fun D => count D (paid I H g xs)) ≤ period q t (fun D => count D (g.induced xs)) := by
  apply compare_sum
  intro r _
  exact Rat.mul_le_mul_of_nonneg_right (Discount.sublist_price (subset I H g xs) _
    (fun e => by unfold indicator; split <;> decide)) (by unfold State.increase; split <;> grind)

theorem late_rate (hist : History I A lam fs s) (fixed : A x = true) (m : d ∈ fs)
    (p : Split J d.before (members xs) rest) (h : Step I A H f g xs)
    (paths : Anchored I A H anchors) (le : Later q d.before) (merged : Merged q H)
    (blocks : ∀ D, J D → Closed H D → T.block D)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D)
    (conn : ∀ D, J D → Closed H D → Connected f.graph M D)
    (pt : Point T f.graph g.graph M (members xs) S v) :
    period d.before d.move.1 (fun D => count D (paid I H g xs)) +
      2*period d.before d.move.1 (onChain S v) + 2*period d.before d.move.1 (unit H anchors) ≤
      2*period d.before d.move.1 (met (members xs)) := by
  have a := hist.snapshot m
  have hit : ∀ e ∈ g.induced xs, members xs e.1 ∧ members xs e.2 :=
    fun _ m => by unfold members; exact of_decide_eq_true (List.mem_filter.mp m).2
  have part := partition hist fixed paths m le merged p h blocks rules
  have deg := pt.degree part (fun _ e => conn _ (p.shared _ e) (all_closed hist paths m le merged p e))
  have ub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr deg) a.delay
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have edge := sub_rate d.before a.delay I H g xs
  rw [boundary_rate p _ hit] at edge
  rw [chain_rate a.sound _ pt.live,met_rate,no_credit le merged paths]
  grind


end

end Mix

end Orienteering.Growth.Completion
