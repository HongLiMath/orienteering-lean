import Orienteering.MixFee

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


/-- Structural facts about the common hierarchy. The degree proof only
needs closed common blocks, and only invokes rules avoiding H. -/
structure Local (I : Instance V) (A : V → Bool) (H : Pairs V) (anchors : List V)
    (J : Region V → Prop) (f g : Wood V) (T : Hierarchy V) (M X Y B : Region V)
    (xs : List V) (S : Region V) (v x : V) : Prop where
  step : Step I A H f g xs
  paths : Anchored I A H anchors
  fixed : A x = true
  incl : ∀ z, A z = true → X z
  cut : Truncation J Y B
  covered : Prune.Sub (onPath H) B
  blocks : ∀ D, J D → Closed H D → T.block D
  keep : ∀ D, J D → Closed H D → Connected f.graph full D
  safe : Safe T x
  trace : Blocks T f.graph B M
  point : Point T f.graph g.graph M (members xs) S v

variable {q₀ : State V}

theorem Local.conn (h : Local I A H anchors J f g T M X Y B xs S v x)
    (D : Region V) (d : J D) (cl : Closed H D) : Connected f.graph M D :=
  h.trace.connected (inside_connected (h.blocks _ h.cut.block (Closed.inside h.covered))
    (h.blocks _ d cl) (h.keep _ h.cut.block (Closed.inside h.covered)) (h.keep _ d cl))

theorem Local.frame (h : Local I A H anchors J f g T M X Y B xs S v x)
    (hist : History I A l fs s) (other : History I A r gs q) (eq : J = joint fs s gs q)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D)
    (merged : Merged q₀ H) (sub : Prune.Sub Y (enlarge A q₀ X))
    (size : (paid I H g xs).length ≤ n) (m : d ∈ fs) (align : Aligned I H d.before f) :
    period d.before d.move.1 (bill (paid I H g xs) H anchors X (members xs) S v) ≤
      fee q₀ J n d := by
  have a := hist.snapshot m
  have xx := h.incl x h.fixed
  have p := h.point
  have root := h.step.pins h.fixed
  obtain ⟨_,base,pos⟩ := fee_parts q₀ J n a.delay
  by_cases ok : SharedActive J d.before (members xs)
  · obtain ⟨ds,part⟩ := split_exists a.sound hist other eq ok
    rw [bill_at]
    by_cases le : Later q₀ d.before
    · by_cases ready : Prune.Sub X (d.before.cell x)
      · have inside := h.cut.least _ (root_shared a.sound h.fixed root ok)
          (sub.trans (enlarge_sub le h.incl ready))
        obtain ⟨zero,off⟩ := after_truncation d.move.1
          ((p.retained.trans h.trace.sub).trans inside) p.live (h.safe p.rule) (kept I H g xs)
        have upper := common_le _ a.delay d.before (F := members xs) root xx
        rw [zero,off,no_credit le merged h.paths]
        grind
      rw [common_none _ ready xx]
      have raw := late_rate hist h.fixed m part h.step h.paths le merged h.blocks rules h.conn p
      grind
    have raw := early_rate hist h.fixed m part h.step align h.paths h.keep rules p
    have cap := common_time a.sound h.fixed xx a.delay
    rw [fee,early,if_neg le]
    grind
  exact unshared hist h.fixed xx m h.step p q₀ anchors size ok


end

end Mix

end Orienteering.Growth.Completion
