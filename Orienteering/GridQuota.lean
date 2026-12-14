import Orienteering.GridEmits

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}

variable {a : V} {i' j' : Nat} {e : Arc V}


/-- The two endpoints of a jump are selected only in the proof. The
algorithm includes the walks for every jump in advance. -/
def Remainder (I : Instance V) (A : V → Bool) (x y : V) (zs : List V)
    (js : List Job) (limit η : Rat) (m : Nat) (δ : Rat) :=
  δ = 0 ∨ ∃ l r us ws, Consecutive (grid js limit η m) l r ∧
    value I (treeSet I A l) < reward I x y zs ∧ reward I x y zs ≤ value I (treeSet I A r) ∧
    Ledger I A l (run I A l).periods (run I A l).last us ∧
    Ledger I A r (run I A r).periods (run I A r).last ws ∧
    δ = extraCost I A l r η us ws x y zs

theorem grid_quota (here : job I A ∈ js) (start : A x = true) (finish : A y = true)
    (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit)
    (a : V) (i j : Nat) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs) :
    ∃ e ∈ allWalks I A a x y i j js limit η m, reward I x y zs ≤ e.credit ∧
      ∃ δ, Remainder I A x y zs js limit η m δ ∧
      e.cost ≤ 2 * (length I x y zs - (I.d a y - I.d a x)) + δ := by
  let g := fun t => value I (treeSet I A t)
  by_cases low : reward I x y zs ≤ g 0
  · have bound := (route_bound I (lam := 0) Rat.le_refl start finish zs incl).2
    have tri := I.triangle a x y
    have zero : (0 : Rat) ∈ grid js limit η m := List.Mem.head _
    refine ⟨arc I A 0 a x y i j,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨0,zero,rfl⟩)),
      low,0,.inl rfl,?_⟩
    change length I x y (ordinary I A 0 x y) + I.d a x - I.d a y ≤ _
    grind
  have high : reward I x y zs ≤ g (top limit js) :=
    last_credit (a := a) (i := i) (j := j) (y := y) here start diam (route x y zs)
  obtain ⟨ts,eq⟩ := first_last js limit η m
  obtain ⟨l,r,pair,below,above⟩ := first_rise g (a := 0) ts (by grind) high
  rw [← eq] at pair
  obtain ⟨_,_,us,ws,k,h,c⟩ := adjacent_table here pair start finish mesh cover diam a i j
  let slot : Slot V := ⟨reward I x y zs,2 * (length I x y zs - (I.d a y - I.d a x)),
    arc I A l a x y i j,arc I A r a x y i j,allWalks I A a x y i j js limit η m⟩
  have br := c zs incl slot (extraCost I A l r η us ws x y zs) rfl Rat.le_refl (included_pair pair)
  have pos := (local_gap here pair).low
  obtain ⟨e,mem,credit,cost⟩ := br.cross (by grind) below above
  refine ⟨e,mem,credit,_,.inr ⟨l,r,us,ws,pair,below,above,k,h,rfl⟩,?_⟩
  dsimp only [slot] at cost
  have sub : reward I x y zs - reward I x y zs = 0 := by grind
  rw [sub,Rat.mul_zero,Rat.add_zero] at cost
  exact cost

def paths (I : Instance V) (A : V → Bool) (x y : V)
    (js : List Job) (limit η : Rat) (m : Nat) :=
  (allWalks I A x x y 0 1 js limit η m).map fun e => e.emit.tail

theorem path_quota (here : job I A ∈ js) (start : A x = true) (finish : A y = true)
    (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit)
    (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs) :
    ∃ p ∈ paths I A x y js limit η m, reward I x y zs ≤ reward I x y p ∧
      ∃ δ, Remainder I A x y zs js limit η m δ ∧
      excess I x y p ≤ 2 * excess I x y zs + δ := by
  obtain ⟨e,mem,credit,δ,d,cost⟩ := grid_quota here start finish mesh cover diam x 0 1 zs incl
  have val := ((all_size here start finish mesh cover diam x 0 1).2 _ mem).1
  obtain ⟨p,eq⟩ := all_encodes mem
  refine ⟨_,List.mem_map.mpr ⟨e,mem,rfl⟩,?_,δ,d,?_⟩
  · rw [eq] at val ⊢
    exact Rat.le_trans credit val
  rw [eq] at cost ⊢
  simp only [List.tail_cons,excess,I.diag] at cost ⊢
  grind

end Orienteering.Growth.Param
