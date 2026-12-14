import Orienteering.BandSpliceLoop
import Orienteering.BandWholeWork

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

def rightWalk (J : Instance V) (x y : V) (A : V → Bool) (H' : Pairs V) (r : Rat) :=
  tidy x y (ordinary J x x y [] 0 Rat.le_refl [] H' A r)

def fresh (A : V → Bool) (H : Pairs V) (w : V) :=
  !(A w || H.any (fun e => decide (w = e.1 ∨ w = e.2)))

def order (J : Instance V) (x y : V) (A : V → Bool) (H H' : Pairs V) (r : Rat) :=
  (rightWalk J x y A H' r).filter (fresh A H)

theorem order_size (J : Instance V) (x y : V) (A : V → Bool) (H H' : Pairs V) (r : Rat) :
    (order J x y A H H' r).length ≤ J.vertices.length :=
  Nat.le_trans (List.length_filter_le ..)
    (nodup_bound _ _ (tidy_proper x y _).1 (fun {_} _ => J.complete _))

theorem right_cover (fixed : A x) (last : A y) (J : Instance V)
    (H H' : Pairs V) (r : Rat) :
    ∀ w ∈ route x y (rightWalk J x y A H' r),
      (A w = true ∨ onPath H w) ∨ w ∈ order J x y A H H' r := by
  intro w m
  by_cases hit : A w = true ∨ onPath H w
  · exact .inl hit
  right
  simp only [route,List.mem_cons,List.mem_append] at m
  have a : w ≠ x := by rintro rfl; exact hit (.inl fixed)
  have c : w ≠ y := by rintro rfl; exact hit (.inl last)
  refine List.mem_filter.mpr ⟨by grind,?_⟩
  have n : ¬ H.any (fun e => decide (w = e.1 ∨ w = e.2)) := by
    intro h
    obtain ⟨e,m,h⟩ := List.any_eq_true.mp h
    exact hit (.inr ⟨_,m,of_decide_eq_true h⟩)
  unfold fresh
  have na : A w = false := by cases h : A w <;> grind
  rw [na,Bool.eq_false_iff.mpr n]
  rfl

theorem right_prize (sel : Selection I a R (route x y xs) qs)
    (pair : Paired (requests x y qs) ts) (pos : 0 ≤ r) (J : Instance V) :
    let A := mark x y x y (requests x y qs)
    let H := arcs ts
    value J (Growth.Completion.keep J H (Growth.run J A r).periods) ≤
      reward J x y (rightWalk J x y A H r) := by
  intro A H
  have ct : Contacts J x R 0 [] (route x y xs) := by simp [Contacts]
  have path := anchored_flow J x y x y pair
  have ok := (plain (setup J pair) ct Rat.le_refl pos path (includes sel)).1
  exact Rat.le_trans ok (tidy_reward J x y _)

def atPair (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : Pairs V) (p : Rat × Rat) :=
  let J := focused I x M
  let A := mark x y x y ds
  let Z := zoneOf M A
  let H := arcs (solve J x A p.1 Z ds h)
  let H' := arcs (solve J x A p.2 Z ds h)
  let vs := order J x y A H H' p.2
  ((I.vertices.filter A).flatMap (fun u => walks J x y A p.1 (loop H u vs))).map
    (List.map (retract x M))

def series (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat)
    (ds : Pairs V) :=
  let J := focused I x M
  let A := mark x y x y ds
  if ds.all (zoneOf M A).inside then
    (neighbors (rates J A x m)).flatMap (atPair I x y M h ds)
  else []

def table (I : Instance V) (x y : V) (M : V → Bool) (h m k : Nat) :=
  (demands I x y k).flatMap (series I x y M h m)

def schedule (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let m := ticks I.vertices.length
  (table I x y (disk I x (beta R)) (m+1) m k).map (tidy x y)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
