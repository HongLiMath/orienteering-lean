import Orienteering.BandSingleTest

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

variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- All admissible selections are constrained at once. In particular
a single reversal and a maximal list need not induce the same flow. -/
def AllTests (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V) (k : Nat) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let m := ticks I.vertices.length
  ∀ qs, Selection I a R (route x y xs) qs → qs.length ≤ k →
    Scales.outside R < Transport.span I qs →
    (Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) →
    qs ∈ choices I k ∧ requests x y qs ∈ demands I x y k ∧
      Necessary I J a x y M qs m (reward I x y xs)

theorem all_tests (fail : Deficit sc I a R x y xs) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (sm : Strip.Small I a R (route x y xs))
    (lim : Strip.Limited I a R (route x y xs)) :
    AllTests I a R x y xs (extra/2+1) := by
  unfold AllTests
  intro M J m qs sel count small big
  have mem := Band.listed I x y count
  exact ⟨mem.1,mem.2,necessary fail rp nd sm lim sel count small big⟩

theorem AllTests.one (tests : AllTests I a R x y xs k) (count : 0 < k)
    (mem : (u,v) ∈ Grid.pairs (route x y xs)) (bad : Grid.bad I a (u,v))
    (small : Scales.outside R < I.d u v)
    (big : Strip.Hit I a R (route x y xs) → R ≤ I.d u v) :
    let M := disk I x (beta R)
    let J := focused I x M
    let m := ticks I.vertices.length
    requests x y [(u,v)] ∈ demands I x y k ∧
      SingleTest I J x y u v M m (reward I x y xs) := by
  have sel : Selection I a R (route x y xs) [(u,v)] :=
    ⟨fun e me => (List.mem_singleton.mp me).symm ▸ mem,
      fun e me => (List.mem_singleton.mp me).symm ▸ bad,by simp [Transport.Separated]⟩
  have row := tests _ sel count (by rwa [singleton_span]) (by rwa [singleton_span])
  exact ⟨row.2.1,row.2.2.single⟩

theorem AllTests.exists_one (tests : AllTests I a R x y xs k) (count : 0 < k)
    (rp : 0 < R) (out : ¬ Strip.Limited I a (Scales.outside R) (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let m := ticks I.vertices.length
    ∃ u v, (u,v) ∈ Grid.pairs (route x y xs) ∧ Grid.bad I a (u,v) ∧
      Scales.outside R < I.d u v ∧ requests x y [(u,v)] ∈ demands I x y k ∧
      SingleTest I J x y u v M m (reward I x y xs) := by
  intro M J m
  by_cases hit : Strip.Hit I a R (route x y xs)
  · obtain ⟨⟨u,v⟩,mem,bad,d⟩ := hit
    change I.d u v = R at d
    have lt : Scales.outside R < I.d u v := by rw [d]; exact (Scales.exterior_pos rp).2
    exact ⟨u,v,mem,bad,lt,tests.one count mem bad lt (by rw [d]; exact fun _ => Rat.le_refl)⟩
  obtain ⟨u,v,mem,bad,lt⟩ := Scales.exceeds out
  exact ⟨u,v,mem,bad,lt,tests.one count mem bad lt (fun h => False.elim (hit h))⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
