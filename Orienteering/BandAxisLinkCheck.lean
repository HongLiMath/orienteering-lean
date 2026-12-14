import Orienteering.BandAxisRingLists

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}

open Wood.Measure


def locate (f : F → Result Bool) : List F → Result (Option F)
  | [] => ⟨none,1⟩
  | v::vs =>
    let a := f v
    if a.out then ⟨some v,a.work+4⟩ else
    let b := locate f vs
    ⟨b.out,a.work+4+b.work⟩

theorem locate_eq (f : F → Result Bool) (ds : List F) :
    (locate f ds).out = ds.find? (fun w => (f w).out) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    rw [locate,List.find?_cons]
    dsimp only
    cases (f a).out <;> simp [ih]

theorem locate_le (h : ds₁.length ≤ n) (w : ∀ z, (f₁ z).work ≤ k) :
    (locate f₁ ds₁).work ≤ n*(k+4)+1 := by
  suffices (locate f₁ ds₁).work ≤ ds₁.length*(k+4)+1 from
    Nat.le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  clear h
  induction ds₁ with
  | nil => simp [locate]
  | cons z ds ih =>
    rw [locate,List.length_cons,Nat.succ_mul]
    have c := w z
    dsimp only
    split <;> dsimp only <;> omega

def linked (I : Instance V) (es : Pairs V) (x y : V) :=
  let b := Wood.Measure.build I ⟨[],[]⟩ es
  let u := lookup x b.out.names
  let v := lookup y b.out.names
  (⟨decide (u.out=v.out),b.work+u.work+v.work+6⟩ : Result Bool)

theorem linked_eq (I : Instance V) (es : Pairs V) (x y : V) :
    (linked I es x y).out = decide (Gap.Link I es x y) := by
  change decide ((Wood.Measure.build I ⟨[],[]⟩ es).out.wood.name x =
    (Wood.Measure.build I ⟨[],[]⟩ es).out.wood.name y) = _
  rw [Wood.Measure.build_eq]
  rfl

def linkRate (n : Nat) := n*(addCost n+4)+1+(3*n+1)+(3*n+1)+6

theorem linked_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n) (x y : V) :
    (linked I es x y).work ≤ linkRate n := by
  obtain ⟨h,w⟩ := Wood.Measure.build_le I ⟨[],[]⟩ es hi (Nat.zero_le _)
  have c := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  have a (v : V) := Nat.le_trans (lookup_bound v _) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 h) _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c (a x)) (a y)) _

theorem link_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => linkRate (f N) := by
  have h := ((constant 3).times p).plus (constant 1)
  have a := ((h.plus h).plus (constant 6)).plus
    ((p.times ((h.plus (constant 4)).plus (constant 2))).plus (constant 1))
  exact ((((p.times (a.plus (constant 4))).plus (constant 1)).plus h).plus h).plus (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
