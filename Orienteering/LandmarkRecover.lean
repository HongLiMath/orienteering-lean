import Orienteering.LandmarkTicks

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

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)


theorem restore_path (last : p y) (o : List V) :
    reward (focused I x p) x y o ≤ reward I x y (o.filterMap (back x p)) ∧
      length I x y (o.filterMap (back x p)) ≤ length (focused I x p) x y o := by
  let B : DP.Labels V := ⟨fun _ => x, fun i => if i = 0 then [] else I.vertices⟩
  have pr := focused_pr I x p B (i₀ := 0) (i₁ := 1)
    (fun z _ => by simpa [B] using I.complete z)
  have l : back x p x = some x := by simp [back,retract_first]
  have r : back x p y = some y := by simp [back,retract,last]
  refine ⟨?_,pr.length_le l r o⟩
  have eq : (route x y o).filterMap (back x p) = route x y (o.filterMap (back x p)) := by
    simp [route,List.filterMap_append,l,r]
  apply pr.collect_le (route x y o) _ I.once
  intro u _ m _ z hit
  rw [← eq]
  exact List.mem_filterMap.mpr ⟨u,m,hit⟩

theorem Funded.restored
    (fund : Funded (g.data c I x) (g.taskOf c x y) zs js limit η ρ m h₀)
    (keep : ∀ z ∈ route x y zs, filterAt I x g.u c.width g.points z)
    (mesh : Mesh (g.data c I x) (g.taskOf c x y) js limit η m)
    (sizes : Counts (g.data c I x) (g.taskOf c x y) h₀)
    (saved : allowance I.vertices.length h₀ (500*c.width) η ρ + save ≤ 0) :
    ∃ p ∈ g.paths c I x y js limit η m,
      reward I x y zs ≤ reward I x y p ∧
      length I x y p + save ≤ 2*length I x y zs - I.d x y := by
  obtain ⟨e,mem,o,em,credit,cost⟩ := fund.line mesh sizes
  change e.emit = x :: o at em
  let p := filterAt I x g.u c.width g.points
  have last : p y := keep y (by simp [route])
  have first : p x := keep x (.head _)
  have a := restore_path (I := I) (x := x) last o
  refine ⟨o.filterMap (back x p), List.mem_map.mpr ⟨e,mem,by rw [em];rfl⟩,?_,?_⟩
  · rw [← focused_reward I x y zs keep]
    exact Rat.le_trans credit a.1
  change length (focused I x p) x y o ≤ 2*length (focused I x p) x y zs -
    ((screen I x g.u c.width g.points).d x y - (screen I x g.u c.width g.points).d x x) +
    allowance I.vertices.length h₀ (500*c.width) η ρ at cost
  rw [focused_length I x x y zs keep, screen_metric first last, screen_metric first first,I.diag] at cost
  have := a.2
  grind

theorem no_split_in_ball
    (left : I.d task.u task.plan.x ≤ 250*task.width)
    (right : I.d task.u task.plan.y ≤ 250*task.width) :
    ¬ Splits I task zs js limit η ρ m := by
  rintro ⟨f,_,ne,_,_,kept⟩
  have together (z : V) (a : I.d task.u z ≤ 250*task.width) : f task.u = f z :=
    kept (task.u,z) (List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨I.complete z,decide_eq_true a⟩,rfl⟩)
  exact ne (by rw [← together _ left, ← together _ right])

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
