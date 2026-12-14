import Orienteering.BandAxisExtensionLists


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


open Virtual
variable {choices leftSide rightSide pool₀ bank₀ : List (List (Trip V))} {E P Z F₀ : Nat}


/-- The same two pool lists are used for the endpoint candidates and
for extensions. The motion contains both endpoints and every change. -/
def useMotion (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l r η : Rat) (j m : Nat) (v : Motion V) :=
  let a := loadPool I A cfg l j
  let d := loadPool I A cfg r j
  let u := loadBank I A cfg l r j
  let p := endList I A b l j v.first a.out
  let q := endList I A b r j v.last d.out
  let e := makeMenu I A b l r η j m v.steps v.last
  let w := allExtensions I A b l r η j m v a.out d.out u.out
  charged (a.work+d.work+u.work+9) (joinRows (joinRows (joinRows p q) e) w)

theorem use_motion_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (j m n p : Nat) (d : Layout V) :
    (useMotion I A b cfg l r η j m (fromPaths I A b l r limit n p d)).out =
      Loops.combined I A b cfg l r η limit m n p d := by
  simp only [useMotion,charged,joinRows,load_pool,load_bank,extensions_eq,menu_eq,Loops.combined]
  simp only [fromPaths,end_list_eq,Series.candidates]

def useRate (N h k j m K U : Nat) :=
  let P := poolRate N j K
  let Z := bankRate N j U
  let a := endListRate N h k j P K
  let b := menuRate N h k k j m
  let c := extensionRate N h k j m P Z K U
  P+P+Z+9+appendCost (appendCost (appendCost a a) b) c+4

theorem use_motion_le (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lo : 0 ≤ l)
    (hi : 0 ≤ r) (cb : PlanSize b h) (sz : SmallMotion u₁ k) (η : Rat) (j m : Nat) :
    Fits (useMotion I A b cfg l r η j m u₁)
      (useRate I.vertices.length h k j m cfg.small cfg.large) := by
  have a := pool_le I A cfg lo j
  have d := pool_le I A cfg hi j
  have u := bank_le I A cfg lo hi j
  have x := a.size
  have y := d.size
  have z := u.size
  rw [load_pool] at x y
  rw [load_bank] at z
  have p := end_list_le I A lo cb sz.first x j
  have q := end_list_le I A hi cb sz.last y j
  have e := menu_le I A lo hi cb sz.steps sz.paths sz.last η j m
  have w := extensions_le I A lo hi cb sz x y z η j m
  simp only [useMotion,load_pool,load_bank]
  exact charge_le (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a.work d.work) u.work) 9)
    (join_le (join_le (join_le p q) e) w)

theorem use_poly {a b c d : Nat → Nat} (p : Poly a) (q : Poly b)
    (r : Poly c) (s : Poly d) (K U : Nat) :
    Poly fun N => useRate N (a N) (b N) (c N) (d N) K U :=
  let x := pool_poly r K
  let y := bank_poly r U
  let z := end_list_poly p q r x K
  let v := append_poly (append_poly z z) (menu_rate_poly p q q r s)
  let w := append_poly v (extensions_poly p q r s x y K U)
  ((((x.plus x).plus y).plus (constant 9)).plus w).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
