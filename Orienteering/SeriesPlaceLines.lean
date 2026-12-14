import Orienteering.SeriesMap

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}


theorem Aligned.place (path : Aligned I a N₀ i₀ i₁ cols ref fee)
    (sel : DP.Selection (row cols ε l r).slots ds₀) :
    ∃ ls, PlacedLines I N₀ i₀ i₁ cols ref fee ds₀ ls := by
  induction path generalizing ds₀ with
  | nil i =>
    cases sel
    exact ⟨[],by simp,rfl,rfl,rfl,Rat.le_refl,Rat.le_refl,.empty i,rfl⟩
  | @cons i j k d ds x y f g here rest ih =>
    change DP.Selection (d.atPair l r :: (row ds ε l r).slots) ds₀ at sel
    cases sel with
    | @cons _ e _ es mem rest' =>
      obtain ⟨w,mw,src,dst,reward,cost,rep⟩ := here e mem
      obtain ⟨line,ok,rx,rf,eq⟩ := rep.line
      obtain ⟨ls,data⟩ := ih rest'
      refine ⟨line::ls,List.forall_mem_cons.mpr ⟨ok,data.valid⟩,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [total,rx,data.ref_eq]
      · rw [total,rf,data.fee_eq]
      · rw [List.map_cons,eq]
        exact congrArg (fun x => d.target + x) data.quota
      · rw [List.map_cons,eq]
        change e.credit + score es ≤ w.credit + hi (ls.map Line.slot)
        have := data.reward
        grind
      · rw [List.map_cons,eq]
        change w.cost + DP.base (ls.map Line.slot) ≤ e.cost + DP.cost es
        have := data.cost
        grind
      · rw [List.map_cons,eq]
        apply Joins.next _ data.joins
        intro z mz
        obtain rfl := List.mem_singleton.mp mz
        exact ⟨mw,src,dst⟩
      rw [List.length_cons,List.length_cons,data.count]

def finalStage (ls : List (Line V)) : DP.Stage V := ⟨0,0,ls.map Line.slot⟩

omit [DecidableEq V] in
theorem PlacedLines.stage (p : PlacedLines I N₀ 0 N₀.sink cols ref fee ds₀ proofs)
    (q : total Column.target cols = quota) (reward : quota ≤ score ds₀)
    (room : DP.cost ds₀ ≤ Program.reserve ref fee R') (count : cols.length ≤ 2*n) :
    let s := finalStage proofs
    DP.Chain quota (lo s.slots) [s] ∧ StageProof I N₀ n quota ref fee R' s := by
  refine ⟨.step (.done (Rat.le_trans reward p.reward)),⟨0,proofs,Rat.le_refl,(Rat.mul_zero _).symm,rfl,p.valid,
    p.ref_eq,p.fee_eq,?_⟩,p.quota.trans q,Rat.le_refl,p.joins,?_⟩
  · have k := Program.totals p.valid
    rw [p.ref_eq,p.fee_eq] at k
    have le := p.cost
    unfold Program.reserve at room
    simp only [finalStage]
    grind
  change (proofs.map Line.slot).length ≤ 2*n
  rw [List.length_map,p.count]
  exact count

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
