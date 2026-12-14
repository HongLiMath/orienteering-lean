import Orienteering.LeafMasks

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

def priority (I : Instance V) (f : Wood V) (ps : List (V → Bool)) (xs : List V)
    (p r : V → Bool) :=
  ps.all fun b => decide (included I b p = true → disjoint I r b = true →
    eligible f.links xs b = true → False)

theorem priority_iff (h : Describes T ps) :
    priority I f ps xs p r = true ↔
      ∀ {B}, T.rule B → Prune.Sub B (accepts p) → Away (accepts r) B →
        Leaf f.graph (members xs) B → False := by
  simp only [priority,List.all_eq_true,decide_eq_true_eq,included_iff,disjoint_iff,eligible_iff]
  constructor
  · intro all B d
    obtain ⟨b,m,rfl⟩ := (h _).mp d
    exact all b m
  exact fun t b e => t ((h _).mpr ⟨b,e,rfl⟩)

/-- The priority condition forbids skipping a disjoint eligible rule.
If the chosen part is not a rule, it must satisfy the spanning test. -/
def testPart (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V)
    (p r : V → Bool) :=
  included I r p && (eligible f.links xs r && (proper xs p r &&
    (priority I f ps xs p r && (isRule I ps r || testSpan bs xs p r))))

theorem testPart_iff (h : Lists T bs ps) (m : r ∈ bs) :
    testPart I f bs ps xs p r = true ↔ Part T f.graph (members xs) (accepts p) (accepts r) := by
  simp only [testPart,Bool.and_eq_true,Bool.or_eq_true,included_iff,eligible_iff,proper_iff,
    priority_iff h.2,isRule_iff h.2,span_iff h]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨(h.1 _).mpr ⟨r,m,rfl⟩,a,b,c,d,e⟩
  exact fun a => ⟨a.inside,a.exit,a.proper,a.noOther,a.payment⟩

def pick (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V)
    (p : V → Bool) := bs.find? (testPart I f bs ps xs p)

theorem pick_ok (h : Lists T bs ps) (eq : pick I f bs ps xs p = some r) :
    Part T f.graph (members xs) (accepts p) (accepts r) :=
  (testPart_iff h (List.mem_of_find?_eq_some eq)).mp (List.find?_some eq)

theorem pick_none (h : Lists T bs ps) (a : Ready T f.graph (members xs) (accepts p))
    (eq : pick I f bs ps xs p = none) (mv : v ∈ xs) (pv : accepts p v) :
    ∀ w, members xs w → accepts p w → w = v := by
  intro w mw pw
  apply Classical.byContradiction
  intro ne
  obtain ⟨D,k⟩ := pick_part a ⟨v,w,mv,pv,mw,pw,ne⟩
  obtain ⟨r,m,same⟩ := (h.1 _).mp k.block
  subst D
  exact List.find?_eq_none.mp eq _ m ((testPart_iff h m).mpr k)

end Wood

end Orienteering.Growth.Param
