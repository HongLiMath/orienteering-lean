import Orienteering.BandAxisComputeCommon
import Orienteering.BandAxisTrimTable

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
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}

variable {lo hi : Strip.State V} {R₀ : Rat}


structure LocalInput (V : Type) where
  base : Instance V
  position : V → Rat
  restore : V → Option V
  keep : V → Bool

def localInput (c : Parameters) (I : Instance V) (a x y : V) (g : Rat)
    (nn : 0 ≤ β) (w : Guess V) : Result (LocalInput V) :=
  let f := trimTable c I x g β w
  let us := posts x y w
  let t := commonTables (focused I x f.out) (axis I a x f.out) x us nn
  let r := tabulate I (none : Option V)
    (fun v => ⟨some (retract x f.out (retract x t.out.2.2 v)),12⟩)
  let fixed := tabulate I false (Search.flag w)
  let setup := 12*(w.steps.length+us.length+1)
  ⟨⟨t.out.1,t.out.2.1,r.out,fixed.out⟩,f.work+t.work+r.work+fixed.work+setup⟩

theorem local_eq (c : Parameters) (I : Instance V) (a x y : V) (g : Rat)
    (nn : 0 ≤ β) (w : Guess V) :
    let f := trim c I x g β w
    let us := posts x y w
    (localInput c I a x y g nn w).out =
      ⟨Search.space c I a x y g β nn w,coord I a x us β f,restoreAt I a x us β f,w.fixed⟩ := by
  simp only [localInput,trim_eq,common_eq,tabulated,Search.flag_eq]
  rfl

def localWork (c : Parameters) (N : Nat) :=
  trimWork c N+commonWork N (2*c.M)+tabWork N 12+
    tabWork N (2*c.M+2*c.U+4)+12*(c.M+2*c.M+1)

theorem local_le (I : Instance V) (a x y : V) (g : Rat) (nn : 0 ≤ β)
    (ok : Bounded c.M c.U w) :
    (localInput c I a x y g nn w).work ≤ localWork c I.vertices.length := by
  let f := (trimTable c I x g β w).out
  have p := posts_bound x y ok
  dsimp only [localInput]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (trim_le I x g β ok) (common_le (focused I x f) (axis I a x f) x nn p)) ?_)
    (tab_le I false (Search.flag w) (Search.flag_le ok)))
    (Nat.mul_le_mul_left 12 (Nat.add_le_add_right (Nat.add_le_add ok.2.2.1 p) 1))
  apply tab_le
  exact fun _ => Nat.le_refl _

theorem local_poly (c : Parameters) : Poly (localWork c) :=
  (((((trim_poly c).plus (common_poly _)).plus (tab_poly input (constant 12))).plus
    (tab_poly input (constant _))).plus (constant _))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
