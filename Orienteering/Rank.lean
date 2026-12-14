import Orienteering.Peel

/-! Count the edges of a forest after contracting disjoint connected
sets. The edge list has one orientation per undirected edge. -/
namespace Orienteering.Prune

variable {V : Type} {G : Graph V} {U A B : Region V} {x y : V}

def merge (A B : Region V) : Region V := fun x => A x ∨ B x

theorem Connected.mergeAlong (ca : Connected G U A) (cb : Connected G U B)
    (ux : U x) (uy : U y) (ax : A x) (by' : B y) (edge : G.edge x y) :
    Connected G U (merge A B) := by
  intro D i j ui hmi uj hmj di dj
  apply Classical.byContradiction
  intro fail
  have agree : ∀ {S : Region V}, Connected G U S → Sub S (merge A B) →
      ∀ {p q}, U p → S p → U q → S q → (D p ↔ D q) := by
    intro S c sub p q up sp uq sq
    constructor
    · intro dp
      exact Classical.byContradiction fun dq => by
        obtain ⟨l,r,h,sl,sr⟩ := c D p q up sp uq sq dp dq
        exact fail ⟨l,r,h,sub sl,sub sr⟩
    · intro dq
      exact Classical.byContradiction fun dp => by
        obtain ⟨l,r,h,sl,sr⟩ := c D q p uq sq up sp dq dp
        exact fail ⟨l,r,h,sub sl,sub sr⟩
  have eq : D x ↔ D y := by
    constructor
    · exact fun dx => Classical.byContradiction fun dy =>
        fail ⟨x,y,⟨ux,uy,dx,dy,edge⟩,.inl ax,.inr by'⟩
    · exact fun dy => Classical.byContradiction fun dx =>
        fail ⟨y,x,⟨uy,ux,dy,dx,G.symm edge⟩,.inr by',.inl ax⟩
  have all : ∀ v, U v → merge A B v → (D v ↔ D y) := by
    rintro v uv (av | bv)
    · exact (agree ca (fun _ a => .inl a) uv av ux ax).trans eq
    · exact agree cb (fun _ b => .inr b) uv bv uy by'
  exact dj ((all j uj hmj).mpr ((all i ui hmi).mp di))

abbrev Cells (V : Type) := List (Region V)
abbrev Pairs (V : Type) := List (V × V)

def Apart (cs : Cells V) :=
  ∀ ⦃A B⦄, A ∈ cs → B ∈ cs → A ≠ B → Away A B

def NoRepeat (es : Pairs V) :=
  es.Pairwise fun a b => ¬ ((b.1 = a.1 ∧ b.2 = a.2) ∨ (b.1 = a.2 ∧ b.2 = a.1))

structure Cross (G : Graph V) (U : Region V) (cs : Cells V) (e : V × V) : Prop where
  src : U e.1
  dst : U e.2
  edge : G.edge e.1 e.2
  hasL : ∃ A ∈ cs, A e.1
  hasR : ∃ B ∈ cs, B e.2
  sep : ∀ C ∈ cs, C e.1 → C e.2 → False

variable {cs : Cells V} {es : Pairs V}

/-- Remove all copies of each chosen predicate. This also works for
lists that contain empty cells. -/
theorem remove_two (a : A ∈ cs) (b : B ∈ cs) (ne : A ≠ B) :
    ∃ ds : Cells V, (∀ D, D ∈ ds ↔ D ∈ cs ∧ D ≠ A ∧ D ≠ B) ∧
      ds.length + 2 ≤ cs.length := by
  classical
  let p : Region (Region V) := fun D => D ≠ A
  let q : Region (Region V) := fun D => D ≠ A ∧ D ≠ B
  have b1 : number cs p < number cs full :=
    number_strict cs (fun _ _ => trivial) a trivial (fun r => r rfl)
  have b2 : number cs q < number cs p :=
    number_strict cs (fun _ t => t.1) b ne.symm (fun t => t.2 rfl)
  have b3 : number cs full ≤ cs.length := List.length_filter_le _ _
  exact ⟨cs.filter (fun D => @decide (q D) (Classical.propDecidable _)), by simp [q],
    show number cs q + 2 ≤ cs.length by omega⟩

theorem forest_rank (tree : Forest G U) (nonempty : cs ≠ [])
    (apart : Apart cs) (conn : ∀ D ∈ cs, Connected G U D)
    (unique : NoRepeat es) (arcs : ∀ e ∈ es, Cross G U cs e) :
    es.length + 1 ≤ cs.length := by
  induction es generalizing cs with
  | nil => exact List.length_pos_iff.mpr nonempty
  | cons edge es ih =>
    have h := arcs edge (.head _)
    obtain ⟨A,a,ax⟩ := h.hasL
    obtain ⟨B,b,by'⟩ := h.hasR
    have ne : A ≠ B := by intro eq; exact h.sep B b (eq ▸ ax) by'
    obtain ⟨ds,mem,size⟩ := remove_two a b ne
    let ns := merge A B :: ds
    have away : ∀ D ∈ ds, Away (merge A B) D := by
      intro D d v hv dv
      obtain ⟨dc,da,db⟩ := (mem D).mp d
      exact hv.elim (fun av => apart a dc da.symm av dv) (fun bv => apart b dc db.symm bv dv)
    have sep : Apart ns := by
      intro C D c d cd
      rcases List.mem_cons.mp c with rfl | c <;> rcases List.mem_cons.mp d with rfl | d
      · exact (cd rfl).elim
      · exact away D d
      · exact (away C c).flip
      · exact apart ((mem C).mp c).1 ((mem D).mp d).1 cd
    have nc : ∀ D ∈ ns, Connected G U D := by
      intro D d
      rcases List.mem_cons.mp d with rfl | d
      · exact (conn A a).mergeAlong (conn B b) h.src h.dst ax by' h.edge
      · exact conn _ ((mem D).mp d).1
    have map : ∀ v, (∃ D ∈ cs, D v) → ∃ D ∈ ns, D v := by
      rintro v ⟨D,d,dv⟩
      by_cases da : D = A
      · exact ⟨_,.head _,.inl (da ▸ dv)⟩
      by_cases db : D = B
      · exact ⟨_,.head _,.inr (db ▸ dv)⟩
      exact ⟨D,.tail _ ((mem D).mpr ⟨d,da,db⟩),dv⟩
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp unique
    have next : ∀ e ∈ es, Cross G U ns e := by
      intro e em
      have t := arcs e (.tail _ em)
      refine ⟨t.src,t.dst,t.edge,map _ t.hasL,map _ t.hasR,?_⟩
      intro D d dp dq
      rcases List.mem_cons.mp d with eq | d
      · subst D
        rcases dp with ap | bp <;> rcases dq with aq | bq
        · exact t.sep _ a ap aq
        · exact fresh e em (.inl (tree A B (apart a b ne) (conn _ a) (conn _ b)
            _ _ _ _ h.src h.dst t.src t.dst ax by' ap bq h.edge t.edge))
        · exact fresh e em (.inr (tree A B (apart a b ne) (conn _ a) (conn _ b)
            _ _ _ _ h.src h.dst t.dst t.src ax by' aq bp h.edge (G.symm t.edge)).symm)
        · exact t.sep _ b bp bq
      · exact t.sep D ((mem D).mp d).1 dp dq
    have smaller := ih (cs := ns) (by simp [ns]) sep nc tail next
    simp only [ns,List.length_cons] at smaller ⊢
    omega

end Orienteering.Prune
