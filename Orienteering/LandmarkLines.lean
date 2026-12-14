import Orienteering.LandmarkMarginBound
import Orienteering.SeriesForms

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

variable (h : Sampled I task xs zs chosen) (mesh : Mesh I task js limit η m)
  (sizes : Counts I task h₀) (outside : Outside I task xs zs js limit η ρ)

def Splits (I : Instance V) [DecidableEq V] (d : Task V) (zs : List V)
    (js : List Job) (limit η ρ : Rat) (m : Nat) :=
  Cuts.Around I d.plan.x d.plan.y ρ zs (protect I d.u d.width)
    (Cuts.catalog I d.activeSet js limit η m)

def Funded (I : Instance V) [DecidableEq V] (d : Task V) (zs : List V)
    (js : List Job) (limit η ρ : Rat) (m h₀ : Nat) :=
  ∃ pick, Loops.Coherent (grid js limit η m) (top limit js) 0
    (⟨reward I d.plan.x d.plan.y zs,
      baseline I d.plan zs + allowance I.vertices.length h₀ d.diam η ρ,
      d.all I js limit η m,pick⟩ : Loops.Column V)

variable {e : DP.Arc V}

theorem form_ends (mem : e ∈ task.ends I lam) : Loops.Form I task.plan e := by
  obtain ⟨f,_,v⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp v
  exact ⟨_,rfl⟩

theorem form_all (mem : e ∈ task.all I js limit η m) : Loops.Form I task.plan e := by
  obtain ⟨⟨l,r⟩,_,c⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp c with z | z
  · exact (List.mem_append.mp z).elim (fun m => form_ends m) (fun m => form_ends m)
  rcases List.mem_append.mp z with offers | ends
  · obtain ⟨p,_,q⟩ := List.mem_flatMap.mp offers
    exact Loops.form_candidates (b := reroute task.plan p.1) q
  obtain ⟨f,_,q⟩ := List.mem_flatMap.mp ends
  exact Loops.form_table (b := reroute task.plan (task.paths I r f)) q

omit [DecidableEq V] in
theorem one_line {c : Loops.Column V}
    (coh : Loops.Coherent (grid js limit η m) (top limit js) 0 c) :
    ∃ e ∈ c.lines, c.target ≤ e.credit ∧ e.cost ≤ c.base := by
  obtain ⟨l,r,_,es,sel,credit,cost⟩ := Loops.choose_stage (cols := [c])
    (quota := c.target) (res := c.base) (fun d md => by
      obtain rfl := List.mem_singleton.mp md
      exact coh) (by simp [total,Rat.add_zero]) (by decide) (by simp [total,Rat.add_zero]; exact Rat.le_refl)
  cases sel with
  | cons mem tail =>
    cases tail
    refine ⟨_,mem,?_,?_⟩
    · simpa [DP.score,total,Rat.add_zero] using credit
    simpa [DP.cost,total,Rat.add_zero] using cost

include mesh sizes in
theorem Funded.line (fund : Funded I task zs js limit η ρ m h₀) :
    ∃ e ∈ task.all I js limit η m, ∃ p,
      e.emit = task.plan.x :: p ∧
      reward I task.plan.x task.plan.y zs ≤ reward I task.plan.x task.plan.y p ∧
      length I task.plan.x task.plan.y p ≤ 2*length I task.plan.x task.plan.y zs -
        (I.d task.plan.a task.plan.y - I.d task.plan.a task.plan.x) +
          allowance I.vertices.length h₀ task.diam η ρ := by
  obtain ⟨pick,coh⟩ := fund
  obtain ⟨e,mem,credit,cost⟩ := one_line coh
  have val := (sizes.full mesh).2 e mem
  obtain ⟨p,eq⟩ := form_all mem
  have em := congrArg DP.Arc.emit eq
  have co := congrArg DP.Arc.cost eq
  refine ⟨e,mem,p,em,?_,?_⟩
  · rw [em] at val
    exact Rat.le_trans credit val
  dsimp only [baseline] at co cost
  grind

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
