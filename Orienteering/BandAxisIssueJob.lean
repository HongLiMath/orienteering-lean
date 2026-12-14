import Orienteering.BandAxisArrangeJobs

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

variable {plan₀ : Carve.Plan V} {s₀ : Settings V}


def withLayout (s : Settings V) (I : Instance V) (A : V → Bool) (d : Layout V)
    (back : V → Option V) (i j : Nat) (y : V) : Query V :=
  let sides₀ := d.gaps.flatMap (Search.sides s)
  let task := Completion.Plan.mk [] d.gaps (legal s.p sides₀ s.β) I.vertices.length
    s.a s.x s.y 0 1
  queryOf I A task (Carve.stock s.g (Regions.base d) s.B s.K) d s.n
    (Carve.Precision.rounds I.vertices.length s.m) back i j y

/-- Every generated query uses this same vertex type. Only at the
interface to a book is the vertex type packaged into a job. -/
structure Request (V : Type) where
  setting : Settings V
  data : Instance V
  keep : V → Bool
  layout : Layout V
  restore : V → Option V
  start : Nat
  stop : Nat
  tip : V

def Request.asQuery (r : Request V) :=
  withLayout r.setting r.data r.keep r.layout r.restore r.start r.stop r.tip

/-- The walks of a query use a reward table restricted to its pair
of ports. A distance cell is copied once and both past lists may
be searched for each reward. The layout is built just once. -/
def prepareItem (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (k : Nat) (w : Guess V) : Result (Request V) :=
  let x := L.vertex i
  let N := I.vertices.length
  let z := localInput c I a x y g nn w
  let K := copyData (Cuts.muted z.out.base (assigned L i j)) 4 (32*(k+N+1))
  let s := setup I x x y g β c.M c.U c.D c.H c.K c.C (factor c.M c.F) (N+1) z.out.position
  let d := arrangeJobs s K.out w.anchors w.steps
  ⟨⟨s,K.out,z.out.keep,d.out,z.out.restore,i,j,y⟩,
    z.work+K.work+d.work+1024*(N+k+w.steps.length+1)⟩

theorem issue_eq (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (k : Nat) (w : Guess V) :
    (prepareItem c I L i j a y g nn k w).out.asQuery = item c I L i j a y g β nn w := by
  simp only [prepareItem,Request.asQuery,local_eq,copy_eq,arrange_eq,item,data_eq]
  rfl

def issueCost (c : Parameters) (N k : Nat) :=
  localWork c N+copyWork N 4 (32*(k+N+1))+arrangeCost c.D c.H c.M+1024*(N+k+c.M+1)

theorem issue_le (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (k : Nat) (ok : Bounded c.M c.U w) :
    (prepareItem c I L i j a y g nn k w).work ≤ issueCost c I.vertices.length k := by
  let x := L.vertex i
  let J := data c I L i j a y g β nn w
  let s := settings c I L i a y g β w
  have h := copy_le J 4 (32*(k+I.vertices.length+1))
  have sz : J.vertices = I.vertices := data_size ..
  rw [sz] at h
  simp only [prepareItem,local_eq,copy_eq,← data_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (local_le I a x y g nn ok) h)
    (layout_le s J ok)) (Nat.mul_le_mul_left 1024 (Nat.add_le_add_right
      (Nat.add_le_add_left ok.2.2.1 _) 1))

theorem issue_poly (c : Parameters) {f : Nat → Nat} (u : Poly f) :
    Poly fun N => issueCost c N (f N) :=
  (((local_poly c).plus (copy_poly input (constant 4)
    ((constant 32).times ((u.plus input).plus (constant 1))))).plus (constant _)).plus
      ((constant 1024).times (((input.plus u).plus (constant _)).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
