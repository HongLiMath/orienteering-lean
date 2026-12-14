import Orienteering.SeriesAccount
import Orienteering.BandAxisLower

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {stop x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}


/-- Read the interval from left to right. The right endpoint of
a window is the start of the remaining layout. The final scalar is the
change from the chosen potential increment to the cost convention of
Plan.offer. It enters width and gain with opposite coefficients, so it
cancels in every test of the form 2 * width + gain. -/
inductive Layout (V : Type) where
  | stop (x : V) (offset : Rat)
  | gap (g : Gap.Slot V) (rest : Layout V)
  | win (x : V) (jobs : List (Group V)) (links devs : Pairs V)
      (axis : Option (V → Rat)) (rest : Layout V)

namespace Layout

def start : Layout V → V
  | .stop x _ => x
  | .gap g _ => g.l
  | .win x _ _ _ _ _ => x

def last : Layout V → V
  | .stop x _ => x
  | .gap _ d | .win _ _ _ _ _ d => d.last

def gaps : Layout V → List (Gap.Slot V)
  | .stop _ _ => []
  | .gap g d => g::d.gaps
  | .win _ _ _ _ _ d => d.gaps

def groups : Layout V → List (Group V)
  | .stop _ _ => []
  | .gap _ d => d.groups
  | .win _ js _ _ _ d => js ++ d.groups

def transitions : Layout V → Pairs V
  | .stop _ _ => []
  | .gap _ d => d.transitions
  | .win _ _ es _ _ d => es ++ d.transitions

def width (I : Instance V) (a : V) : Layout V → Rat
  | .stop _ offset => offset
  | .gap _ d => width I a d
  | .win x _ _ _ axis d =>
      axis.getD (I.d a) d.start - axis.getD (I.d a) x + width I a d

/-- The progress of all windows along one specified potential. -/
def progress (p : V → Rat) : Layout V → Rat
  | .stop _ _ => 0
  | .gap _ d => progress p d
  | .win x _ _ _ _ d => p d.start - p x + progress p d

def gain (I : Instance V) : Layout V → Rat
  | .stop _ offset => -2*offset
  | .gap _ d => gain I d
  | .win _ _ _ devs _ d => Transport.span I devs + gain I d

def edges (sol : Group V → List (Trip V)) : Layout V → Pairs V
  | .stop _ _ => []
  | .gap _ d => edges sol d
  | .win _ js es _ _ d => (Batch.allArcs js sol ++ es) ++ edges sol d

def changes (rng : Group V → V) (sol alt : Group V → List (Trip V)) : Layout V → Moves V
  | .stop _ _ => []
  | .gap _ d => changes rng sol alt d
  | .win _ js es _ _ d =>
    lifted (fun H => (H ++ es) ++ edges sol d) (shift rng sol alt js) ++
    lifted ((Batch.allArcs js alt ++ es) ++ ·) (changes rng sol alt d)

end Layout

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

structure Demand (I : Instance V) (A : V → Bool) (anchors : List V) (a x y : V)
    (jobs : List (Group V)) (links devs : Pairs V) (axis : Option (V → Rat) := none) : Prop where
  marked : ∀ e ∈ links, A e.1 ∧ e.1 ∈ anchors
  req : ∀ v, total (divergence v) (jobs.flatMap Group.qs ++ links) =
    total (divergence v) (requests x y devs)
  spread : ∃ R, (∀ z ∈ devs, I.d z.1 z.2 ≤ R) ∧
    devs.Pairwise fun z w => axis.getD (I.d a) w.1 + 3*R ≤ axis.getD (I.d a) z.1
  dev : ∀ z ∈ devs, 2*(axis.getD (I.d a) z.2 - axis.getD (I.d a) z.1) < I.d z.1 z.2
  lip : ∀ u v, axis.getD (I.d a) v - axis.getD (I.d a) u ≤ I.d u v

inductive Fits (I : Instance V) (A : V → Bool) (anchors : List V) (a : V) : Layout V → Prop where
  | stop (x) (offset) : Fits I A anchors a (.stop x offset)
  | gap {g d} : Gap.Slot.r g = Layout.start d → Fits I A anchors a d →
      Fits I A anchors a (.gap g d)
  | win {x jobs links devs axis d} : Demand I A anchors a x (Layout.start d) jobs links devs axis →
      Fits I A anchors a d → Fits I A anchors a (.win x jobs links devs axis d)

structure Placed (I : Instance V) (A : V → Bool) (anchors : List V) (a : V) (fs : List (Frame V))
    (amount : Group V → Rat) (α : Rat) (d : Layout V) (H : Pairs V) : Prop where
  layout : ∀ p, Gap.Pattern p d.start d.last d.gaps H (d.progress p)
  paths : Rooted I A anchors H
  long : 2*d.width I a + d.gain I ≤ 2*total (metric I) H
  panel : ∃ K, Panel I A anchors fs amount d.groups α K ∧ H.Perm (K ++ d.transitions)


end Series

end Restricted

end Orienteering.Growth.Completion
