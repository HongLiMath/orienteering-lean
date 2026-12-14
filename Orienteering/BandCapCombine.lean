import Orienteering.BandCapLoops

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion Growth.Completion.Restricted Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops Growth.Param
namespace Prefix
variable [DecidableEq V] {A : V → Bool} {b : Completion.Plan V} {cfg : Scheme V}
    {l r η limit : Rat} {m n p₀ : Nat} {d : Layout V} {js : List Job}

def changesAt (k : Nat) (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) :=
  let f := Growth.run I A l
  let ms := runChanges I A b.x l r limit n p₀ d
  let last := runPaths I A r limit n p₀ d
  join k (collectRows k
    (fun e => candidatesFor I (Virtual.reroute b e.1) e.2 f.periods f.last) ms)
    (Return.table I A (Virtual.reroute b last) l r η m)

omit [DecidableEq V] in
theorem joined {U : Type} {u v xs ys : List U}
    (l : u = xs.take k) (r : v = ys.take k) :
    join k u v = (xs++ys).take k := by
  rw [l,r,← join_eq]
  simp only [join,List.take_take,Nat.min_self]

theorem changes_eq (k : Nat) :
    changesAt k I A b l r η limit m n p₀ d =
      (Completion.Restricted.Series.candidates I A b l r η limit m n p₀ d).take k := by
  unfold changesAt Completion.Restricted.Series.candidates Completion.Restricted.Series.menu Completion.Restricted.Series.offers
  dsimp only
  rw [collect_eq]
  rw [← join_eq]
  simp only [join,List.take_take,Nat.min_self]

def merged (k : Nat) (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) :=
  join k (join k (join k (atEnds k I A b cfg l limit n p₀ d)
    (atEnds k I A b cfg r limit n p₀ d)) (changesAt k I A b l r η limit m n p₀ d))
    (loops k I A b cfg l r η limit m n p₀ d)

theorem merged_eq (k : Nat) :
    merged k I A b cfg l r η limit m n p₀ d =
      (combined I A b cfg l r η limit m n p₀ d).take k := by
  exact joined (joined (joined (ends_eq k) (ends_eq k)) (changes_eq k)) (loops_eq k)

def truncated (k : Nat) (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (η limit : Rat) (m n p₀ : Nat) (js : List Job) (d : Layout V) :=
  collectRows k (fun pair => merged k I A b cfg pair.1 pair.2 η limit m n p₀ d)
    (neighbors (grid js limit η m))

theorem truncated_eq (k : Nat) :
    truncated k I A b cfg η limit m n p₀ js d =
      (whole I A b cfg η limit m n p₀ js d).take k :=
  collect_prefix k _ _ (fun _ => merged_eq k) _

end Prefix

end Orienteering.Discount.Carve.Band
