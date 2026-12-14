import Orienteering.GrowthDebit

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


def period (s : State V) (t : Rat) (g : Region V → Rat) :=
  total (fun r => g (s.cell r) * s.increase t r) s.roots

def prices (fs : List (Frame V)) (g : Region V → Rat) :=
  total (fun f => period f.before f.move.1 g) fs

theorem prices_next (fs : List (Frame V)) (s : State V) (o : Offer V) (g : Region V → Rat) :
    prices (fs ++ [⟨s,o⟩]) g = prices fs g + period s o.1 g := by
  rw [prices,total_append]
  simp only [total,Rat.add_zero]
  rfl

def left (I : Instance V) (lam : Rat) (rows : V → List (Atom V)) (z : V) :=
  lam * I.w z - total Atom.price (rows z)

/-- The last field is a single identity for all linear measurements of the
prices. In particular it applies to a cut, an edge, or a chain of blocks. -/
structure Ledger (I : Instance V) (A : V → Bool) (lam : Rat) (fs : List (Frame V))
    (s : State V) (rows : V → List (Atom V)) : Prop where
  account : Account I A s (left I lam rows)
  valid : ∀ z, ∀ d ∈ rows z, Block fs s d.cell ∧ d.cell z
  saturated : ∀ D, Rule fs D → ∀ z, D z →
    A z = false ∧ lam * I.w z ≤ total (internal D) (rows z)
  measure : ∀ g : Region V → Rat, total (fun d => g d.cell * d.price) (I.vertices.flatMap rows) = prices fs g

variable {rows : V → List (Atom V)}

theorem ledger_start (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    Ledger I A lam [] (start I A lam) (fun _ => []) := by
  constructor
  · constructor
    · intro z _
      have := Rat.mul_nonneg pos (I.positive z)
      simp only [left,total]
      grind
    · intro r _ _
      simp only [groupSum,start,id_eq,column_eq]
      rw [single_sum I.once,if_pos (I.complete r)]
      simp only [left,total]
      grind
  · simp
  · simp [Rule]
  · intro g
    rw [total_flat]
    exact sum_zero I.vertices

def put (s : State V) (rows : V → List (Atom V)) (d : V → Rat)
    (pos : ∀ z, 0 ≤ d z) (z : V) : List (Atom V) :=
  ⟨s.cell z,d z,pos z⟩ :: rows z

omit [DecidableEq V] in
theorem left_put (I : Instance V) (s : State V) (rows : V → List (Atom V)) (lam : Rat)
    (d : V → Rat) (pos : ∀ z, 0 ≤ d z) :
    left I lam (put s rows d pos) = fun z => left I lam rows z - d z := by
  funext z
  simp only [left,put,total]
  grind

theorem Ledger.extend (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (ok : next I s = some o) {d : V → Rat} (p : Debit I A s o.1 (left I lam rows) d) :
    Ledger I A lam (fs ++ [⟨s,o⟩]) (step I s o) (put s rows d p.nonneg) := by
  have cash := l.account.advance h.sound p
  constructor
  · rw [left_put]
    exact l.account.step h.sound ok p
  · intro z u m
    rcases List.mem_cons.mp m with e | old
    · subst u
      exact ⟨block_old _ (current ..),rfl⟩
    have prev := l.valid z u old
    exact ⟨block_old _ prev.1,prev.2⟩
  · intro C rule z cz
    rcases (rule_next ..).mp rule with old | ⟨x,e,rfl⟩
    · obtain ⟨az,low⟩ := l.saturated _ old z cz
      refine ⟨az,?_⟩
      have := p.nonneg z
      rw [put,total,internal]
      split <;> (try dsimp only) <;> grind
    obtain ⟨t,m⟩ := o
    cases e
    obtain ⟨live,fin,eq⟩ := chosen_expiry ok
    have zero : (s.advance I t).cash ((s.advance I t).rep x) = 0 := by
      have mem : s.rep x ∈ s.live := live
      simp [State.advance,mem,fin,eq]
      grind
    have paid := cash.empty (h.sound.advance ok) fin zero z cz
    refine ⟨unmarked h.sound fin cz,?_⟩
    have old : total (internal (s.cell x)) (rows z) = total Atom.price (rows z) := by
      apply congr_total
      intro a ma
      obtain ⟨ba,az⟩ := l.valid z a ma
      have sub : Prune.Sub a.cell (s.cell x) :=
        fun _ hv => Eq.trans (h.contained ba az hv) cz
      exact if_pos sub
    have sub : Prune.Sub (s.cell z) (s.cell x) := fun _ hv => Eq.trans hv cz
    rw [put,total,internal,if_pos sub,old]
    change left I lam rows z - d z = 0 at paid
    unfold left at paid
    change _ ≤ d z + _
    grind
  · intro g
    rw [prices_next,total_flat]
    simp only [put,total]
    rw [Prune.Path.add_sum,regroup h.sound g d,← total_flat,l.measure]
    have eq : total (fun r => g (s.cell r) * groupSum I s r d) s.roots = period s o.1 g := by
      apply congr_total
      intro r m
      rw [p.sum r m]
    rw [eq,Rat.add_comm]

theorem History.ledger (h : History I A lam fs s) :
    ∃ rows, Ledger I A lam fs s rows := by
  induction h with
  | beginRun pos => exact ⟨_,ledger_start _ _ pos⟩
  | event prev ok ih =>
    obtain ⟨rows,l⟩ := ih
    obtain ⟨d,p⟩ := l.account.debit prev.sound ok
    exact ⟨_,l.extend prev ok p⟩

theorem Ledger.cap (l : Ledger I A lam fs s rows) (z : V) (az : A z = false) :
    total Atom.price (rows z) ≤ lam * I.w z := by
  have := l.account.nonneg z az
  unfold left at this
  grind

theorem Ledger.allocation (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    {X : Region V} (incl : ∀ z, A z = true → X z) :
    Allocation I h.hierarchy X rows lam 0 := by
  refine ⟨Rat.le_refl,l.valid,?_,?_⟩
  · intro z out
    have e : A z = false := by have := incl z; grind
    rw [Rat.add_zero]
    exact l.cap z e
  · intro C rule
    left
    intro z cz
    obtain ⟨az,low⟩ := l.saturated C rule z cz
    exact ⟨_,Rat.le_refl,l.cap z az,by grind⟩

end Orienteering.Growth
