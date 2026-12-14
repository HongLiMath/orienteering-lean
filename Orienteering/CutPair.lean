import Orienteering.CutBridge

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)

variable {K L R : Region V} {b₀ : V → Bool}

open Side

namespace Neighbors
variable (u : Neighbors I A l r η ε fs s gs q us ws)

include u in
theorem jump (fixed : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (left : Truncation (Block fs s) (vertices x y zs) (members xs))
    (right : Truncation (Block gs q) (vertices x y zs) (members ys))
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : table I fs s gs q a x y i j ⊆ slot.menu) :
    Bridge slot (4*l) (bill I fs gs us ws x y zs η ε)
      (ordinaryScore I fs s xs) (ordinaryScore I gs q ys) := by
  obtain ⟨_,_,_,_,_,c,_,_,p,mp,rfl⟩ :=
    truncations u.middle.left u.middle.right u.middle.whole (X := vertices x y zs) (x := x) (.head _)
  have ends : p ∈ masks I fs s gs q x y :=
    List.mem_filter.mpr ⟨mp,(Bool.and_eq_true _ _).mpr
      ⟨c.sub (incl x fixed),c.sub (incl y finish)⟩⟩
  have jointCut : Truncation (joint fs s gs q) (vertices x y zs) (members (inBlock I p)) := by
    rw [inBlock_eq]; exact c
  exact u.interpolate (a := a) (i := i) (j := j) fixed finish zs incl left right jointCut
    slot target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    (fun _ m => items (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p,ends,m⟩))))

end Neighbors

def cutTable (I : Instance V) (A : V → Bool) (l r : Rat) (a x y : V) (i j : Nat) :=
  let f := run I A l
  let g := run I A r
  Neighbors.table I f.periods f.last g.periods g.last a x y i j

def minimal (I : Instance V) (A : V → Bool) (t : Rat) (X : Region V) (xs : List V) :=
  let f := run I A t
  Truncation (Block f.periods f.last) X (members xs)

def scoreAt (I : Instance V) (A : V → Bool) (t : Rat) (xs : List V) :=
  let f := run I A t
  ordinaryScore I f.periods f.last xs

def JumpCost (I : Instance V) (A : V → Bool) (l r η : Rat) (x y : V) (zs : List V) (δ : Rat) :=
  let f := run I A l
  let g := run I A r
  ∃ us ws, Ledger I A l f.periods f.last us ∧ Ledger I A r g.periods g.last ws ∧
    δ = Neighbors.bill I f.periods g.periods us ws x y zs η (2 * error I.vertices.length η)

theorem cut_pair (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true) (mesh : 0 ≤ η)
    (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit) (a : V) (i j : Nat) :
    let table := cutTable I A l r a x y i j
    SoundMenu I y (Neighbors.tableSize I.vertices.length) table ∧
    ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
      ∃ δ, JumpCost I A l r η x y zs δ ∧
        ∀ xs ys, minimal I A l (vertices x y zs) xs → minimal I A r (vertices x y zs) ys →
          ∀ slot : Slot V, slot.target = reward I x y zs →
          slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)) →
          table ⊆ slot.menu → Bridge slot (4*l) δ (scoreAt I A l xs) (scoreAt I A r ys) := by
  have gap := local_gap here pair
  obtain ⟨us,k⟩ := (record I A gap.low).1.ledger
  obtain ⟨ws,g⟩ := (record I A (Rat.le_trans gap.low gap.order)).1.ledger
  have u := neighbors_at here pair start mesh cover diam k g
  refine ⟨u.all_sizes start finish a i j,?_⟩
  intro zs incl
  exact ⟨_,⟨us,ws,k,g,rfl⟩,fun _ _ left right =>
    u.jump (a := a) (i := i) (j := j) start finish zs incl left right⟩

namespace Neighbors

end Neighbors

end

end Orienteering.Growth.Param
