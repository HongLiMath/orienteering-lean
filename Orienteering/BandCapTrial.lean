import Orienteering.BandCapCombine

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks
open Scales
namespace Band
variable {E q slots : Nat}

def earlyEntries (e : Trial V) (s : Scales slots (variationFactor q) E) (k : Nat) (I : Instance V) (a : V) (d : Nat) (R : Rat) (n : Nat) :=
  let f := e.region s I a d R
  let N := f.J.vertices.length
  let m := Precision.ticks N s.maximum (4*s.budget) E q
  let η := Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R)
  Band.Prefix.truncated k f.J e.fixed (onePlan a e.x e.y) (s.cfg R f) η ((spanUnits q:Rat)*R)
    m n (Precision.rounds N m) [job f.J e.fixed] (e.layout s I a d R)


theorem early_eq (e : Trial V) (s : Scales slots (variationFactor q) E)
    (k : Nat) (I : Instance V) (a : V) (d : Nat) (R : Rat) (n : Nat) :
    earlyEntries e s k I a d R n = (e.entries s I a d R n).take k :=
  Prefix.truncated_eq k

def earlyPaths (s : Scales slots (variationFactor q) E) (k : Nat) (I : Instance V) (a : V) (d : Nat) (R : Rat)
    (e : Trial (Node V (subdivisions d))) : List (List V) :=
  let n := subdivisions d
  let c := clip (subdivide I n) (.inl a) e.x q R
  ((earlyEntries e s k c.metric c.a d R (hops I n)).map (fun line => line.emit.tail)).map
    fun ys => (e.recover s c d R ys).filterMap restore


theorem earlyPaths_eq (s : Scales slots (variationFactor q) E)
    (k : Nat) (I : Instance V) (a : V) (d : Nat) (R : Rat) (e : Trial (Node V (subdivisions d))) :
    earlyPaths s k I a d R e = (s.outputs I a d R e).take k := by
  unfold earlyPaths outputs Trial.paths
  simp only [early_eq,List.map_take]

def earlyLibrary (s : Scales slots (variationFactor q) E) (I : Instance V) (a : V) (R : Rat) (x y : V) :=
  (s.trials I s.fineDepth).flatMap fun e =>
    if e.x = .inl x ∧ e.y = .inl y then (earlyPaths s (s.outputBound I.vertices.length) I a s.fineDepth R e).map (tidy x y)
    else []


theorem earlyLibrary_eq (s : Scales slots (variationFactor q) E)
    (I : Instance V) (a : V) (R : Rat) (x y : V) :
    earlyLibrary s I a R x y = s.library I a R x y := by
  unfold earlyLibrary Scales.library retainedPaths
  simp only [earlyPaths_eq]

end Band

end Orienteering.Discount.Carve
