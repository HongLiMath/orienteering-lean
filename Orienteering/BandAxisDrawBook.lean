import Orienteering.BandAxisFrameBound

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

variable {issue : List (Port V) → Result (List (Proposal V))}


def draw (I : Instance V) (a b : V) (ps : List (Port V)) (os : List (Proposal V))
    (issue : List (Port V) → Result (List (Proposal V))) :=
  let f := frame I a b ps os
  let best := issue f.out.1
  let result := install I a b f.out.1 (f.out.2 ++ best.out)
  (⟨(f.out.1,result.out),f.work+best.work+4*(f.out.2.length+1)+result.work+6⟩ : Result _)

def emitted (d : Book V) :=
  d.queries.flatMap fun q => q.emit d.tasks d.limit d.mesh d.times

theorem draw_eq (I : Instance V) (a b : V) (d : Draft V)
    (eq : (issue (d.makeBook I a b).ports).out = emitted (d.makeBook I a b)) :
    (draw I a b d.extraPorts d.extraWalks issue).out =
      ((d.makeBook I a b).ports,(d.makeBook I a b).network I a b) := by
  simp only [draw,frame_eq,install_eq]
  change ((d.makeBook I a b).ports,networkAt I a b (d.makeBook I a b).ports
    ((d.makeBook I a b).fixed ++ (issue (d.makeBook I a b).ports).out)) = _
  rw [eq]; rfl

def drawCost (N k m h q : Nat) :=
  frameCost N k+q+4*(m+1)+installCost N k m h+6

theorem draw_poly {f g p u v : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly p)
    (d : Poly u) (e : Poly v) :
    Poly fun N => drawCost (f N) (g N) (p N) (u N) (v N) :=
  ((((frame_poly a b).plus e).plus ((constant 4).times (c.plus (constant 1)))).plus
    (install_poly a b c d)).plus (constant 6)

structure Card (I : Instance V) (d : Book V) (k m h : Nat) : Prop where
  ports : d.ports.length+2 ≤ k
  past : ∀ p ∈ d.ports, p.past.length ≤ I.vertices.length
  num : d.all.length ≤ m
  volume : ∀ v ∈ d.all, Payload.volume v ≤ h

theorem draw_le (I : Instance V) (a b : V) (d : Draft V)
    (spec : Card I (d.makeBook I a b) k m h)
    (eq : (issue (d.makeBook I a b).ports).out = emitted (d.makeBook I a b))
    (work : (issue (d.makeBook I a b).ports).work ≤ q) :
    (draw I a b d.extraPorts d.extraWalks issue).work ≤ drawCost I.vertices.length k m h q := by
  let z := d.makeBook I a b
  have num : z.fixed.length ≤ m := by
    have w := spec.num
    change (z.fixed ++ emitted z).length ≤ m at w
    rw [List.length_append] at w
    omega
  have ports : z.ports.length ≤ k := Nat.le_trans (Nat.le_add_right ..) spec.ports
  simp only [draw,frame_eq]
  change (frame I a b d.extraPorts d.extraWalks).work+
    (issue (d.makeBook I a b).ports).work + 4*(z.fixed.length+1) +
    (install I a b z.ports (z.fixed ++ (issue (d.makeBook I a b).ports).out)).work+6 ≤ _
  rw [eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (frame_le _ _ _ _ spec.ports) work)
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right num 1)))
    (install_le spec.past ports spec.num spec.volume a b)) 6

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
