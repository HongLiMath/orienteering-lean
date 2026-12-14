import Orienteering.MixTable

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

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}


theorem Grid.block (a : Grid I A x l r η limit m js) (yx : Y x) :
    ∃ p ∈ blockList I (run I A l).periods (run I A l).last,
      Truncation (shared I A l r) Y (members (inBlock I p)) := by
  have whole {t} (pos : 0 ≤ t) : Block (run I A t).periods (run I A t).last full :=
    .inr ⟨x,by funext z; exact propext (iff_of_true trivial (Growth.connected I pos a.fixed z))⟩
  have h := (record I A a.sides.1).1
  have all : shared I A l r full := ⟨whole a.sides.1,whole a.sides.2.2⟩
  obtain ⟨C,cut⟩ := truncate_exists (T := h.hierarchy) I all yx (fun _ m => m.1)
  obtain ⟨p,mp,eq⟩ := listed_block h cut.block.1
  exact ⟨p,mp,eq.symm ▸ cut⟩

/-- One table covers every gap between the scores obtained by applying
the common rules to the two completed trees on their common truncation.
Neither a comparison walk nor a quota enters the table construction. -/
theorem exchange_quota (a : Grid I A o.x l r η limit m js)
    (pos : 0 ≤ τ) (merged : Merged (sample I A l τ) o.H)
    (suit : Suitable I A o β W L R) (paths : Anchored I A o.H anchors)
    (incl : ∀ z, A z = true → z ∈ route o.x o.y zs) :
    let menu := table I A o l r η m
    menu.length ≤ bound I.vertices.length o.H.length m ∧
    ∃ rs us, Truncation (shared I A l r)
          (enlarge A (sample I A l τ) (vertices o.x o.y zs)) (members rs) ∧
      Ledger I A l (run I A l).periods (run I A l).last us ∧
      ∀ q, score I A o l r rs (finish I o.H (run I A l).periods) < q →
        q ≤ score I A o l r rs (finish I o.H (run I A r).periods) →
        ∃ e ∈ menu, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [o.y]) ∧
          e.cost ≤ 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)) +
            4*l*(q - reward I o.x o.y zs) +
            budget I A o l η τ us anchors zs W L R (o.H.length+6*I.vertices.length+1) := by
  let X := vertices o.x o.y zs
  let Y := enlarge A (sample I A l τ) X
  obtain ⟨p,mem,cut⟩ := a.block (Y := Y) (.inl (incl o.x a.fixed))
  obtain ⟨us,u⟩ := (record I A a.sides.1).1.ledger
  have h : Setup I A o l r η limit τ m js us anchors zs Y (members (inBlock I p)) β W L R :=
    ⟨a,u,paths,suit.priced,incl,pos,merged,fun _ m => m,fun _ m => .inl m,
      (domain cut.sub merged paths).used,cut⟩
  refine ⟨table_size I A o a.sides.1 a.sides.2.1 η m,_,us,cut,u,?_⟩
  let empty : DP.Arc V := ⟨o.i,o.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I o.x o.y zs,
    2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)),empty,empty,table I A o l r η m⟩
  have br := h.exchange (slot := slot) rfl rfl (fun _ e => List.mem_flatMap.mpr ⟨p,mem,e⟩)
  intro q lo hi
  obtain ⟨e,me,credit,cost⟩ := br.cross (Rat.mul_nonneg (by decide) a.sides.1) lo hi
  exact ⟨e,me,credit,table_safe I A o l r η m e me,cost⟩


end Mix

end Orienteering.Growth.Completion
