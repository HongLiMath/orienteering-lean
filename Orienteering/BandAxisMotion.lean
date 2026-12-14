import Orienteering.BandAxisSwitchWalk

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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}


structure Motion (V : Type) where
  first : Pairs V
  last : Pairs V
  steps : Moves V

structure SmallMotion (u : Motion V) (k : Nat) : Prop where
  first : u.first.length ≤ k
  last : u.last.length ≤ k
  steps : u.steps.length ≤ k
  paths : Payload.Bounded u.steps k

omit [DecidableEq V] in
theorem SmallMotion.enlarge {u : Motion V} (b : SmallMotion u k) (le : k ≤ K) :
    SmallMotion u K :=
  ⟨Nat.le_trans b.first le,Nat.le_trans b.last le,Nat.le_trans b.steps le,
    Payload.mono b.paths le⟩

/-- During a change on the left, the right side stays at its first
value. During a change on the right, the left side is at its last
value. The connector is used by every intermediate arc list. -/
def attach (u : Motion V) (links : Pairs V) (v : Motion V) :=
  let l := Meter.walk (fun p : Pairs V × Pairs V =>
    ⟨((p.1++links)++v.first,(p.2++links)++v.first),
      8*(p.1.length+p.2.length+links.length+1)⟩) u.steps
  let tail := u.last++links
  let r := Meter.walk (fun p : Pairs V × Pairs V =>
    ⟨(tail++p.1,tail++p.2),8*(tail.length+1)⟩) v.steps
  let out : Motion V := ⟨(u.first++links)++v.first,tail++v.last,l.out++r.out⟩
  let copy := 16*(u.first.length+u.last.length+links.length+l.out.length+1)
  (⟨out,l.work+r.work+copy⟩ : Result _)

omit [DecidableEq V] in
theorem attach_eq (u : Motion V) (links : Pairs V) (v : Motion V) :
    (attach u links v).out =
      ⟨(u.first++links)++v.first,(u.last++links)++v.last,
        lifted (fun H => (H++links)++v.first) u.steps ++
          lifted ((u.last++links)++·) v.steps⟩ := by
  simp only [attach,Meter.walk_out,lifted]

def attachCost (k : Nat) :=
  counted k (8*(k+k+k+1))+counted k (8*(k+k+1))+16*(k+k+k+k+1)

omit [DecidableEq V] in
theorem attach_le {u v : Motion V} (l : SmallMotion u k) (h : es.length ≤ k)
    (r : SmallMotion v k) : (attach u es v).work ≤ attachCost k := by
  simp only [attach,Meter.walk_out,List.length_map,List.length_append]
  refine Nat.add_le_add (Nat.add_le_add (mapped l.steps ?_).work (mapped r.steps ?_).work)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l.first l.last) h) l.steps) 1))
  · intro p m
    obtain ⟨a,b⟩ := l.paths _ m
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) h) 1)
  exact fun _ _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add l.last h) 1)

theorem attach_poly {f : Nat → Nat} (p : Poly f) : Poly fun n => attachCost (f n) :=
  let d := p.plus p
  let a := counted_poly p ((constant 8).times ((d.plus p).plus (constant 1)))
  let b := counted_poly p ((constant 8).times (d.plus (constant 1)))
  (a.plus b).plus ((constant 16).times (((d.plus p).plus p).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
