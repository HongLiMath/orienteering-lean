import Orienteering.ParamTests

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

variable {P : Rat → Cursor V} {test : Rat → Bool}

theorem step_regular (I : Instance V) (h : Brackets test w) (a : Regular w P) :
    let v := refineRange I test w P
    Brackets test v ∧ Within v w ∧ Regular v (fun z => tick I (P z)) := by
  let v := refineRange I test w P
  obtain ⟨ok,sub,ordered⟩ := refine_spec I h a
  have reg : Regular v P := a.restrict sub
  refine ⟨ok,sub,?_⟩
  let u := firstPoint v
  have mu : In v u := (interior ok.lt).1
  have eq (z : Rat) (mz : In v z) :
      next I (P z).state = (selection I (P u)).map (instantiate I (P z)) :=
    selected (reg.same _ _ mu mz) (ordered _ _ mu mz)
  cases chosen : selection I (P u) with
  | none =>
    apply reg.congr
    intro z m
    simp [tick,eq z m,chosen]
  | some o =>
    by_cases yes : evalTerm I (P u) o.1 ≤ (P u).time
    · have duration := reg.eval I o.1
      have next := (reg.elapsed (I := I) mu duration).event (I := I) mu o.2
      apply next.congr
      intro z m
      have le : evalTerm I (P z) o.1 ≤ (P z).time := (ordered u z mu m o.1 .clock).mp yes
      simp only [tick,eq z m,chosen,Option.map_some,instantiate,if_pos le]
      rfl
    · apply reg.congr
      intro z m
      have no : ¬evalTerm I (P z) o.1 ≤ (P z).time := fun bad =>
        yes ((ordered u z mu m o.1 .clock).mpr bad)
      simp only [tick,eq z m,chosen,Option.map_some,instantiate,if_neg no]

/-- Each round replays only the common prefix at two interior multipliers.
It calls the original Boolean test at most once per comparison. -/
def search (I : Instance V) (A : V → Bool) (t : Rat) (test : Rat → Bool) (w : Range) :
    Nat → Range
  | 0 => w
  | n+1 =>
    let b := search I A t test w n
    refineRange I test b (execute I A t n)

theorem search_spec (I : Instance V) (A : V → Bool) (t : Rat) (h : Brackets test w) (n : Nat) :
    let b := search I A t test w n
    Brackets test b ∧ Within b w ∧ Regular b (execute I A t n) := by
  induction n with
  | zero => exact ⟨h,⟨Rat.le_refl,Rat.le_refl⟩,initial_regular ..⟩
  | succ n ih =>
    obtain ⟨good,sub,reg⟩ := ih
    obtain ⟨b,inside,uniform⟩ := step_regular I good reg
    exact ⟨b,inside.trans sub,uniform⟩

inductive Test (V : Type) where
  | linked (x y : V)
  | active (x : V)

def read (e : Test V) (s : State V) : Bool :=
  match e with
  | .linked x y => decide (s.rep x = s.rep y)
  | .active x => decide (s.active x)

def ask (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (z : Rat) :=
  read e (sample I A z t)

theorem read_advance (I : Instance V) (e : Test V) (s : State V) (t : Rat) :
    read e (s.advance I t) = read e s := by cases e <;> rfl

theorem read_same (e : Test V) (k : Same s q) : read e s = read e q := by
  cases e <;> simp only [read,k.rep,k.active]

theorem read_execute (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (z : Rat) :
    ask I A t e z = read e (execute I A t (3*I.vertices.length) z).state := by
  have eq := readout I ⟨start I A z,t⟩ (3*I.vertices.length)
  change probe I (start I A z) t _ = _ at eq
  unfold ask sample
  rw [eq,read_advance]
  rfl

theorem uniform (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V)
    (h : Brackets (ask I A t e) w) :
    let b := search I A t (ask I A t e) w (3*I.vertices.length)
    Brackets (ask I A t e) b ∧ Within b w ∧
    ∀ x y, In b x → In b y → ask I A t e x = ask I A t e y := by
  obtain ⟨ok,sub,regular⟩ := search_spec I A t h (3*I.vertices.length)
  refine ⟨ok,sub,?_⟩
  intro x y mx my
  rw [read_execute,read_execute]
  exact read_same _ (regular.same _ _ mx my)

def MonotoneOn (test : Rat → Bool) :=
  ∀ x y, 0 ≤ x → x ≤ y → test x = true → test y = true

theorem ask_mono (I : Instance V) (fixed : A x = true) (clock : 0 ≤ t) (e : Test V) :
    MonotoneOn (ask I A t e) := by
  intro a b pos le
  cases e with
  | linked u v =>
    simp only [ask,read,decide_eq_true_eq]
    exact pair_test I fixed pos le clock u v
  | active u =>
    simp only [ask,read,decide_eq_true_eq]
    exact live_test I fixed pos le clock u

/-- The value at the breakpoint itself can be either answer. -/
def switch (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (high : Rat) :=
  let test := ask I A t e
  if test 0 || !test high then 0 else
    let b := search I A t test ⟨0,high⟩ (3*I.vertices.length)
    if test (firstPoint b) then b.low else b.high

omit [DecidableEq V] in
theorem between (m : MonotoneOn test) (nonneg : 0 ≤ w.low) (ok : Brackets test w)
    (same : ∀ x y, In w x → In w y → test x = test y)
    (lo : 0 ≤ u) (le : u ≤ z) (left : test u = false) (right : test z = true) :
    let b := if test (firstPoint w) then w.low else w.high
    u ≤ b ∧ b ≤ z := by
  have low : w.low < z := by
    apply Rat.not_le.mp
    intro bad
    have := m z w.low (Rat.le_trans lo le) bad right
    have := ok.left
    grind
  have hi : u < w.high := by
    apply Rat.not_le.mp
    intro bad
    have := m w.high u (Rat.le_trans nonneg (by have := ok.lt; grind)) bad ok.right
    grind
  have inside := (interior ok.lt).1
  dsimp only
  split
  · next yes =>
    refine ⟨Rat.not_lt.mp ?_,by grind⟩
    intro bad
    have := same u _ ⟨bad,hi⟩ inside
    grind
  · next no =>
    refine ⟨by grind,Rat.not_lt.mp ?_⟩
    intro bad
    have := same z _ ⟨low,bad⟩ inside
    grind

theorem switch_exact (I : Instance V) (fixed : A x = true) (clock : 0 ≤ t) (e : Test V)
    {high : Rat} (lo : 0 ≤ u) (le : u ≤ z) (hi : z ≤ high)
    (left : ask I A t e u = false) (right : ask I A t e z = true) :
    u ≤ switch I A t e high ∧ switch I A t e high ≤ z := by
  have m := ask_mono I fixed clock e
  have low : ask I A t e 0 = false := by
    have := m 0 u Rat.le_refl lo
    grind
  have top := m z high (Rat.le_trans lo le) hi right
  have pos : 0 < high := by
    have ne : (0 : Rat) ≠ high := fun eq => by rw [eq] at low; grind
    grind
  have br : Brackets (ask I A t e) ⟨0,high⟩ := ⟨pos,low,top⟩
  obtain ⟨ok,sub,same⟩ := uniform I A t e br
  simp only [switch,low,top,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false]
  exact between m sub.1 ok same lo le left right

end Orienteering.Growth.Param
