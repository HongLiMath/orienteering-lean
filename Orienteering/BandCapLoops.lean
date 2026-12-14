import Orienteering.BandCap

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion Growth.Completion.Restricted Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops Growth.Param
namespace Prefix
variable [DecidableEq V] {A : V → Bool} {b : Completion.Plan V} {cfg : Scheme V}
    {l r η limit : Rat} {m n p₀ : Nat} {d : Layout V} {js : List Job}

def atEnds (k : Nat) (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (lam limit : Rat) (n p₀ : Nat) (d : Layout V) :=
  collectRows k (fun ts => ordinaryList I A (Virtual.reroute b
    (endpoint I A lam limit n p₀ d ts)) lam) (pool I A cfg lam)

def loops (k : Nat) (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) :=
  collectRows k (fun ts => collectRows k (fun vs =>
    collectRows k (fun rs => withLoops I A b l r η limit m n p₀ d ts vs rs)
      (bank I A cfg l r)) (pool I A cfg r)) (pool I A cfg l)

theorem ends_eq (k : Nat) :
    atEnds k I A b cfg l limit n p₀ d = (endpoints I A b cfg l limit n p₀ d).take k :=
  collect_eq ..

theorem loops_eq (k : Nat) :
    loops k I A b cfg l r η limit m n p₀ d =
      (extensions I A b cfg l r η limit m n p₀ d).take k := by
  unfold loops extensions
  apply collect_prefix
  intro ts
  apply collect_prefix
  intro vs
  exact collect_eq ..

end Prefix

end Orienteering.Discount.Carve.Band
