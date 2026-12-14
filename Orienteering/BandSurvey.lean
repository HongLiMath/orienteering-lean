import Orienteering.BandEndpoint

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
open Refine
variable {m : Nat}

def atRate (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h : Nat) (ds : List (V × V)) (l : Rat) :=
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  let Z := channel I (I.d a) u v t B
  let H := arcs (solve J x B l Z ds h)
  ordinary I a x y [u,v] t nn [(x,u),(v,y)] H B l ::
    menu I (I.d a) x y [u,v] t nn [(x,u),(v,y)] H B l

def runRates (I : Instance V) (a x y u v : V) (t : Rat) (nn : 0 ≤ t)
    (h m : Nat) (ds : List (V × V)) :=
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  let Z := channel I (I.d a) u v t B
  if ds.all Z.inside then
    (rates J B x m).flatMap (atRate I a x y u v t nn h ds)
  else []

def survey (I : Instance V) (a x y : V) (t : Rat) (nn : 0 ≤ t)
    (h m k : Nat) : List (List V) :=
  (pairsOf I.vertices I.vertices).flatMap fun e =>
    (demands I e.1 e.2 k).flatMap (runRates I a x y e.1 e.2 t nn h m)

/-- Every row shares its growth record and flow across all quotas. -/
theorem Interior.survey_contains (d : Interior I a x y u v R t xs ys)
    (nn : 0 ≤ t) (sel : Selection I a R (route u v ys) qs)
    (count : qs.length ≤ k) (h m : Nat) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    ∀ l ∈ rates J B x m,
      let H := arcs (solve J x B l Z ds h)
      let ws := survey I a x y t nn h m k
      ordinary I a x y [u,v] t nn [(x,u),(v,y)] H B l ∈ ws ∧
        row I a x y u v t nn l h ds ⊆ ws := by
  intro J ds B Z l mem H ws
  have test : ds.all Z.inside := d.demand_legal nn sel B
  have sub : atRate I a x y u v t nn h ds l ⊆ ws := by
    intro w hit
    refine List.mem_flatMap.mpr ⟨(u,v),pairs_mem.mpr ⟨I.complete u,I.complete v⟩,
      List.mem_flatMap.mpr ⟨ds,(Band.listed I u v count).2,?_⟩⟩
    change w ∈ runRates I a x y u v t nn h m ds
    unfold runRates
    dsimp only
    rw [if_pos test]
    exact List.mem_flatMap.mpr ⟨l,mem,hit⟩
  refine ⟨sub (.head _),?_⟩
  intro w hit
  unfold row at hit
  dsimp only at hit
  rw [if_pos test] at hit
  exact sub (.tail _ hit)

theorem nonneg_rates (J : Instance V) (A : V → Bool) (x : V)
    (mem : lam ∈ rates J A x m) : 0 ≤ lam := by
  unfold rates grid Param.ordered at mem
  rcases List.mem_cons.mp mem with eq|mem
  · rw [eq]; exact Rat.le_refl
  rcases List.mem_append.mp mem with mem|mem
  · have inList := (List.mergeSort_perm ..).subset mem
    exact (of_decide_eq_true (List.mem_filter.mp inList).2).1
  rw [List.mem_singleton.mp mem]
  exact top_nonnegative ..

end Orienteering.Discount.Carve.Band.Boundary
