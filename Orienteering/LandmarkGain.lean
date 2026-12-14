import Orienteering.LandmarkAccount

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}


include ok in
theorem few_gain (data : Built I r u v xs ys out) (tp : 0 ≤ t)
    (off : ∀ w ∈ route u v ys, ¬ r.zone.vet w)
    (root : Rings r.zone [u] out.2)
    (few : Few I r (route u v ys) u (Prune.Path.steps u v xs) k t) :
    let y := better I (r.frames I) (route u v ys) u out
    let qs := requests u v ys
    let len := total (metric I) (arcs y.trips)
    let gain := score I (r.frames I) y.anchors y.trips
    let Ω := insideCost I r (Prune.Path.steps u v xs)
    let B := levy I r qs k t
    Good I r (r.frames I) (route u v ys) u v qs y ∧
    total (metric I) qs ≤ 48*gain + 40*(Ω+B) + 34*I.d u v ∧
    total (metric I) qs + len ≤ 1000*(gain+Ω+B+I.d u v) := by
  let pins := route u v ys
  let qs := requests u v ys
  let fs := r.frames I
  let y := better I fs pins u out
  have start : u ∈ pins := .head _
  have f := clear_profit I fs out.1 off
  have g := bonus_profit I fs out.2 off start data.visits
  have lo := clear_profit I fs out.2 (pins := [u]) (fun w m => off w (by
    obtain rfl := List.mem_singleton.mp m; exact start))
  obtain ⟨good,a,b⟩ := better_spec data.first data.second start root f lo
  have lev := levy_est ok tp qs k
  have len := good.length
  have bound : total (metric I) (arcs y.trips) ≤ score I fs y.anchors y.trips +
      4*total (metric I) qs + 4*levy I r qs k t + 2*I.d u v := by
    have l := lev.2
    change total (metric I) (arcs y.trips) ≤ score I fs y.anchors y.trips +
      4*direct I r qs + 2*I.d u v at len
    grind
  exact ⟨good,balance data.gain data.bonus f g (few_cost few qs) a b bound
    (inside_pos ok.pos _) (delta_nn I qs) lev.1 (I.nonneg _ _)⟩

end Orienteering.Discount.Landmark
