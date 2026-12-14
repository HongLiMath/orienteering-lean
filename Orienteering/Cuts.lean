import Std

/-! Appendix B. A region is a predicate on the original vertex set.
Each cut is measured in the induced graph on the current live set U.
The predicates use unordered adjacency represented by a symmetric relation. -/
namespace Orienteering.Prune

abbrev Region (V : Type) := V → Prop
variable {V : Type}

def Sub (A B : Region V) := ∀ ⦃v⦄, A v → B v
def Away (A B : Region V) := ∀ ⦃v⦄, A v → B v → False
def rest (U A : Region V) : Region V := fun v => U v ∧ ¬ A v
def both (U A : Region V) : Region V := fun v => U v ∧ A v
def one (v : V) : Region V := fun u => u = v
def full : Region V := fun _ => True

structure Graph (V : Type) where
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x

variable {E : Graph V} {U F S A B : Region V} {x y : V}

theorem Sub.trans {A B C : Region V} (h : Sub A B) (k : Sub B C) : Sub A C :=
  fun _ hx => k (h hx)

theorem Away.flip (h : Away A B) : Away B A := fun _ hb ha => h ha hb

def Cut (E : Graph V) (U S : Region V) (x y : V) :=
  U x ∧ U y ∧ S x ∧ ¬ S y ∧ E.edge x y

def Exit (E : Graph V) (U S : Region V) (x y : V) :=
  Cut E U S x y ∧ ∀ a b, Cut E U S a b → a = x ∧ b = y

def Leaf (E : Graph V) (U S : Region V) := ∃ x y, Exit E U S x y

def Connected (E : Graph V) (U S : Region V) :=
  ∀ (D : Region V) (a b : V), U a → S a → U b → S b → D a → ¬ D b →
    ∃ x y, Cut E U D x y ∧ S x ∧ S y

/-- A forest has at most one edge between two disjoint connected sets. -/
def Forest (E : Graph V) (U : Region V) :=
  ∀ A B, Away A B → Connected E U A → Connected E U B →
    ∀ x y a b, U x → U y → U a → U b → A x → B y → A a → B b →
      E.edge x y → E.edge a b → a = x ∧ b = y

theorem Connected.restrict (h : Connected E F A) (sub : Sub F U) :
    Connected E U (both F A) := by
  intro D a b _ ha _ hb da db
  obtain ⟨x,y,⟨hx,hy,dx,dy,e⟩,ax,ay⟩ := h D a b ha.1 ha.2 hb.1 hb.2 da db
  exact ⟨x,y,⟨sub hx,sub hy,dx,dy,e⟩,⟨hx,ax⟩,hy,ay⟩

theorem Forest.restrict (h : Forest E U) (sub : Sub F U) : Forest E F := by
  intro A B dis ac bc x y a b fx fy fa fb ax by' aa bb xy ab
  exact h _ _ (fun _ ha hb => dis ha.2 hb.2) (ac.restrict sub) (bc.restrict sub)
    x y a b (sub fx) (sub fy) (sub fa) (sub fb)
    ⟨fx,ax⟩ ⟨fy,by'⟩ ⟨fa,aa⟩ ⟨fb,bb⟩ xy ab

/-- One way to extend a cut of the surviving graph is to put
the entire pendant region on the side of its surviving neighbor. -/
theorem Connected.remove (h : Connected E U S) (he : Exit E U A x y) :
    Connected E (rest U A) S := by
  classical
  intro D a b ha sa hb sb da db
  let C : Region V := fun v => if A v then D y else D v
  have ca : C a := by simpa [C, ha.2] using da
  have cb : ¬ C b := by simpa [C, hb.2] using db
  obtain ⟨p,q,⟨up,uq,cp,cq,pq⟩,sp,sq⟩ := h C a b ha.1 sa hb.1 sb ca cb
  have ap : ¬ A p := by
    intro hp
    have dy : D y := by simpa [C,hp] using cp
    by_cases hq : A q
    · exact cq (by simpa [C,hq] using dy)
    · have eq := (he.2 p q ⟨up,uq,hp,hq,pq⟩).2
      exact cq (by simp [C, eq, dy])
  have aq : ¬ A q := by
    intro hq
    have eq := (he.2 q p ⟨uq,up,hq,ap,E.symm pq⟩).2
    have dy : D y := by simpa [C,ap,eq] using cp
    exact cq (by simpa [C,hq] using dy)
  exact ⟨p,q,⟨⟨up,ap⟩,⟨uq,aq⟩,by simpa [C,ap] using cp,
    by simpa [C,aq] using cq,pq⟩,sp,sq⟩

theorem Exit.hits (h : Exit E U A x y) (conn : Connected E U B)
    {p q : V} (up : U p) (bp : B p) (ap : A p)
    (uq : U q) (bq : B q) (aq : ¬ A q) : B x ∧ B y := by
  obtain ⟨i,j,ic,bi,bj⟩ := conn A p q up bp uq bq ap aq
  obtain ⟨rfl,rfl⟩ := h.2 i j ic
  exact ⟨bi,bj⟩

/-- When a block is only partially peeled, its entrance must survive. -/
theorem Exit.alive (h : Exit E U A x y) (sub : Sub F U)
    (conn : Connected E F full) {v : V} (fv : F v) (av : A v) (fy : F y) :
    F x := by
  obtain ⟨i,j,hc,_,_⟩ := conn A v y fv trivial fy trivial av h.1.2.2.2.1
  have eq := (h.2 i j ⟨sub hc.1,sub hc.2.1,hc.2.2⟩).1
  exact eq ▸ hc.1

/-- A disjoint rule cannot lose any cut edge while the entrance is
still present, or if the retained endpoint lies outside the rule. -/
theorem Exit.lift (h : Exit E U A x y) (dis : Away A B)
    (sub : Sub F U) (keep : Sub (rest U A) F)
    (same : F x ∨ ¬ B y) (hb : Leaf E F B) : Leaf E U B := by
  obtain ⟨p,q,⟨cp,hp⟩⟩ := hb
  refine ⟨p,q,⟨sub cp.1,sub cp.2.1,cp.2.2⟩,?_⟩
  intro i j hc
  obtain ⟨ui,uj,bi,bj,ij⟩ := hc
  have ai : ¬ A i := fun h => dis h bi
  have fj : F j := by
    by_cases aj : A j
    · obtain ⟨rfl,rfl⟩ := h.2 j i ⟨uj,ui,aj,ai,E.symm ij⟩
      exact same.resolve_right (fun h' => h' bi)
    · exact keep ⟨uj,aj⟩
  exact hp i j ⟨keep ⟨ui,ai⟩,fj,bi,bj,ij⟩

/-- A nontrivial hierarchy block is obtained by joining two children.
No order on the vertices and no bound on the height is needed. -/
inductive Binary (H : Region V → Prop) : Region V → Prop where
  | tip {S} (single : ∀ i j, S i → S j → i = j) : Binary H S
  | fork {S A B} (ha : H A) (hb : H B) (dis : Away A B)
      (cover : ∀ v, S v ↔ A v ∨ B v)
      (left : Binary H A) (right : Binary H B) : Binary H S

structure Hierarchy (V : Type) where
  block : Region V → Prop
  rule : Region V → Prop
  member : ∀ {A}, rule A → block A
  nested : ∀ {A B}, block A → block B → Sub A B ∨ Sub B A ∨ Away A B
  refine : ∀ {A}, block A → Binary block A

/-- Proper rule leaves are given priority over the binary split. -/
def SingleChain (T : Hierarchy V) (E : Graph V) (U S : Region V) :=
  ∀ ⦃A B⦄, T.rule A → T.rule B → Sub A S → Sub B S →
    Leaf E U A → Leaf E U B → Away A B → False

structure Ready (T : Hierarchy V) (E : Graph V) (U S : Region V) : Prop where
  block : T.block S
  tree : Forest E U
  whole : Connected E U full
  localConn : ∀ {B}, T.block B → Sub B S → Connected E U B
  chain : SingleChain T E U S
  exit : Leaf E U S

end Orienteering.Prune
