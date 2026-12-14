import Orienteering.LandmarkCharges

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

theorem quota (sched : Schedule I A width budget₀ u v xs ys n k chosen)
    (wp : 0 < width) (size : 25000000000000000*width ≤ budget₀)
    (grid : Mix.Grid I (jobAt I A l width u v ys).fixed b.x l r η limit m js)
    (time : 0 ≤ t)
    (area : Fits I (jobAt I A l width u v ys).fixed b l t (route u v ys)
      (jobAt I A l width u v ys).zone β W L R)
    (incl : ∀ z, (jobAt I A l width u v ys).fixed z → z ∈ route b.x b.y zs)
    (sub : (steps u v xs).Sublist (steps b.x b.y zs))
    (ctrl : ∀ rows, Ledger I (jobAt I A l width u v ys).fixed l
      ((jobAt I A l width u v ys).frames I) (run I (jobAt I A l width u v ys).fixed l).last rows →
      Control I.d (I.vertices.flatMap rows) b.x b.y zs (steps u v xs) err) :
    let a := (jobAt I A l width u v ys).fixed
    let H := shortAt I A l width budget₀ u v ys (chosen l)
    let K := shortAt I A r width budget₀ u v ys (chosen r)
    let toll := 2*err + W + total L b.gaps + total R b.gaps - 1000000000*(500*width) +
      20*Param.error I.vertices.length η +
      extra I.vertices.length (K.length+6*I.vertices.length+1) η t 0 0
    ∃ ls rs, minimalAt I a b l t zs ls ∧ minimalAt I a b r t zs rs ∧
      ∀ q, ordinaryAt I a (reroute b H) l ls < q → q ≤ ordinaryAt I a (reroute b K) r rs →
        ∃ e ∈ listAt I A b l r η width budget₀ u v ys m n k,
          q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
          e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
            4*l*(q - reward I b.x b.y zs) + toll := by
  let j := jobAt I A l width u v ys
  let a := j.fixed
  let K := shortAt I A r width budget₀ u v ys (chosen r)
  obtain ⟨lo,ord,hi⟩ := grid.sides
  have h := (record I a lo).1
  have h' := (record I a hi).1
  obtain ⟨rows₀,lg⟩ := h.ledger
  obtain ⟨rows₁,rg⟩ := h'.ledger
  obtain ⟨p,mem,start⟩ := selected h (Growth.connected I lo grid.fixed) grid.fixed
    (sample I a l t) (vertices b.x b.y zs)
  obtain ⟨p',_,stop⟩ := selected h' (Growth.connected I hi grid.fixed) grid.fixed
    (sample I a r t) (vertices b.x b.y zs)
  refine ⟨_,_,start,stop,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I b.x b.y zs,
    2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)),empty,empty,
      listAt I A b l r η width budget₀ u v ys m n k⟩
  have br := interval (slot := slot) sched wp size grid time area lg rg incl mem start stop
    rfl rfl (fun _ e => e)
  have c := cost_bound (settings := j) grid lg rg sub (ctrl _ lg) (500*width) W t L R K.length
  let f := fun l => Param.visits Landmark.units (rowsAt I A l width u v ys n k)
  have valid := (length_bound (q₀ := f l + f r) (I := I) (A := A) (width := width)
    (u := u) (v := v) (ys := ys) (n := n) (k := k) lo ord (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) b m η budget₀).2
  intro q left right
  obtain ⟨e,me,credit,cost⟩ := br.cross (Rat.mul_nonneg (by decide) lo) left right
  exact ⟨e,me,credit,valid e me,Rat.le_trans cost (Rat.add_le_add_left.mpr c)⟩

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
