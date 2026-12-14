import Orienteering.MixBill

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


def early (q : State V) (d : Frame V) := if Later q d.before then (0 : Rat) else d.move.1

def fee (q : State V) (J : Region V → Prop) (n : Nat) (d : Frame V) :=
  2*((n : Rat)+2) * period d.before d.move.1 (weightOf (lost J)) + 4 * early q d

omit [DecidableEq V] in
theorem initial_time (cl : Clock fs q t) (pos : ∀ d ∈ fs, 0 ≤ d.move.1) :
    total (early q) fs ≤ t := by
  obtain ⟨pre,post,rfl,le,later⟩ := cl
  have last : total (early q) post = 0 := by
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro d m
    exact if_pos (later d m)
  rw [total_append,last,Rat.add_zero]
  refine Rat.le_trans ?_ le
  have eq (ps : List (Frame V)) : time ps = total (fun d => d.move.1) ps := by
    induction ps with
    | nil => rfl
    | cons d ds ih => exact congrArg (fun a => d.move.1 + a) ih
  rw [eq]
  exact compare_sum (early q) (fun d : Frame V => d.move.1) pre (by
    intro d m
    have := pos d (List.mem_append.mpr (.inl m))
    unfold early; split <;> grind)

theorem fee_total (h : History I A lam fs s) (cl : Clock fs q t)
    (J : Region V → Prop) (n : Nat) :
    total (fee q J n) fs ≤ 2*((n : Rat)+2) * prices fs (weightOf (lost J)) + 4*t := by
  have part := initial_time cl (fun _ m => (h.snapshot m).delay)
  unfold fee prices
  rw [add_sum,total_scale,total_scale]
  grind

theorem fee_parts (q : State V) (J : Region V → Prop) (n : Nat) (nn : 0 ≤ d.move.1) :
    0 ≤ early q d ∧ 0 ≤ 2*((n : Rat)+2) * period d.before d.move.1 (weightOf (lost J)) ∧
    0 ≤ fee q J n d := by
  have a : 0 ≤ early q d := by unfold early; split <;> grind
  have b := Rat.mul_nonneg (show 0 ≤ 2*((n : Rat)+2) by
    have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind) (lost_pos d.before nn J)
  exact ⟨a,b,by unfold fee; grind⟩

theorem reserved (h : Step I A H f g xs) (q : State V) (anchors : List V) (nn : 0 ≤ t) :
    period q t (unit H anchors) ≤ period q t (met (members xs)) := by
  apply compare_sum
  intro z _
  apply Rat.mul_le_mul_of_nonneg_right _ (by unfold State.increase; split <;> grind)
  have m : credit H anchors (q.cell z) → hits (members xs) (q.cell z) := by
    rintro ⟨⟨v,e,m⟩,_⟩
    exact ⟨v,h.used e,m⟩
  unfold unit met
  split <;> split <;> grind

theorem unshared (hist : History I A lam fs s) (fixed : A x = true) (xx : X x) (m : d ∈ fs)
    (h : Step I A H f g xs) (pt : Point T f.graph g.graph M (members xs) S v)
    (q : State V) (anchors : List V) (size : (paid I H g xs).length ≤ n)
    (bad : ¬ SharedActive J d.before (members xs)) :
    period d.before d.move.1 (bill (paid I H g xs) H anchors X (members xs) S v) ≤ fee q J n d := by
  have a := hist.snapshot m
  have nn := a.delay
  have payment := reserved h d.before anchors nn
  have common := common_time a.sound fixed xx nn
  have chain : period d.before d.move.1 (onChain S v) ≤ d.move.1 := by
    rw [chain_rate a.sound _ pt.live]
    unfold chainUnit; split <;> grind
  have raw := raw_rate a.sound nn (paid I H g xs)
  have card := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) nn
  have lost := Rat.mul_le_mul_of_nonneg_left (lost_delay hist m bad)
    (show 0 ≤ 2*((n : Rat)+2) by have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind)
  have z := (fee_parts q J n nn).1
  rw [bill_at,fee]
  grind


end

end Mix

end Orienteering.Growth.Completion
