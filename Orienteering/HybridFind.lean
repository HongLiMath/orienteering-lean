import Orienteering.HybridCut

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

/-- Given any cut separating p from q, some edge crossing it has a
fundamental cut that separates p from q in turn. Shrink a connected
witness whenever the first edge tried lies off the p-q path. -/
theorem Tree.crossing (h : Tree f) (I : Instance V) (jp : J p) (jq : ¬ J q) :
    ∃ i j, Cut f.graph full J i j ∧ ¬ (side I f i j p ↔ side I f i j q) := by
  suffices go : ∀ n D, Connected f.graph full D → D p → D q → number I.vertices D ≤ n →
      ∃ i j, Cut f.graph full J i j ∧ ¬ (side I f i j p ↔ side I f i j q) from
    go _ full h.spanning trivial trivial (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D c dp dq le
    obtain ⟨i,j,cut,di,dj⟩ := c J p q trivial dp trivial dq jp jq
    have k := h.cut I cut.2.2.2.2
    have shrink {R : Region V} {u v} (e : Exit f.graph full R u v)
        (du : D u) (rp : ¬ R p) (rq : ¬ R q) :
        ∃ i j, Cut f.graph full J i j ∧ ¬ (side I f i j p ↔ side I f i j q) := by
      have lt : number I.vertices (both (rest full R) D) < number I.vertices D :=
        number_strict _ (fun _ t => t.2) (I.complete u) du (fun t => t.1.2 e.1.2.2.1)
      exact ih _ (Nat.lt_of_lt_of_le lt le) _
        ((c.remove e).restrict (fun _ _ => trivial)) ⟨⟨trivial,rp⟩,dp⟩
        ⟨⟨trivial,rq⟩,dq⟩ (Nat.le_refl _)
    by_cases eq : side I f i j p ↔ side I f i j q
    · by_cases sp : side I f i j p
      · exact shrink k.flip dj (fun a => a sp) (fun a => a (eq.mp sp))
      exact shrink k di sp (fun a => sp (eq.mpr a))
    exact ⟨i,j,cut,eq⟩

def paint (I : Instance V) (f : Wood V) (p q v : V) : Bool :=
  let h := eraseVertex I f q
  decide (h.name v = h.name p)

theorem paint_iff (I : Instance V) (f : Wood V) (p q v : V) :
    paint I f p q v = true ↔ side I f p q v := by simp [paint,side,part]

def oriented (f : Wood V) := f.links ++ f.links.map Prod.swap

omit [DecidableEq V] in
theorem oriented_iff (f : Wood V) (i j : V) :
    (i,j) ∈ oriented f ↔ f.graph.edge i j := by simp [oriented,graph,Prod.swap]; grind

def check (I : Instance V) (f b : Wood V) (p q : V) (e : V × V) : Bool :=
  paint I b p q e.1 && !paint I b p q e.2 &&
    (paint I f e.1 e.2 p != paint I f e.1 e.2 q)

def selectEdge (I : Instance V) (f b : Wood V) (p q : V) :=
  (oriented f).find? (check I f b p q)

theorem check_iff (I : Instance V) (f b : Wood V) (p q i j : V) :
    check I f b p q (i,j) = true ↔
    side I b p q i ∧ ¬ side I b p q j ∧ ¬ (side I f i j p ↔ side I f i j q) := by
  simp only [check,← paint_iff]
  cases paint I b p q i <;> cases paint I b p q j <;>
    cases paint I f i j p <;> cases paint I f i j q <;> decide

theorem selected (h : Tree f) (k : Tree b) (I : Instance V) (e : b.graph.edge p q) :
    ∃ i j, selectEdge I f b p q = some (i,j) ∧ Cut f.graph full (side I b p q) i j ∧
      ¬ (side I f i j p ↔ side I f i j q) := by
  have c := k.cut I e
  unfold selectEdge
  cases found : (oriented f).find? (check I f b p q) with
  | none =>
    obtain ⟨i,j,⟨_,_,si,sj,ij⟩,ne⟩ := h.crossing I c.1.2.2.1 c.1.2.2.2.1
    have fail := List.find?_eq_none.mp found _ ((oriented_iff ..).mpr ij)
    have ok := (check_iff I f b p q i j).mpr ⟨si,sj,ne⟩
    simp [ok] at fail
  | some w =>
    obtain ⟨i,j⟩ := w
    obtain ⟨si,sj,ne⟩ := (check_iff ..).mp (List.find?_some found)
    exact ⟨i,j,rfl,⟨trivial,trivial,si,sj,(oriented_iff ..).mp (List.mem_of_find?_eq_some found)⟩,ne⟩

end Wood

end Orienteering.Growth.Param
