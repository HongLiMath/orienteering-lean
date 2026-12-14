import Orienteering.BandAxisPlanEntries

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

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}

open Wood.Measure

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}


def joinRows {F : Type} (a b : Result (List F)) :=
  (⟨a.out++b.out,a.work+b.work+3*a.out.length+5⟩ : Result _)

def appendCost (m k : Nat) := m+k+3*m+5

theorem join_le {a b : Result (List F)} (x : Fits a m) (y : Fits b k) :
    Fits (joinRows a b) (appendCost m k) := by
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add x.work y.work)
    (Nat.mul_le_mul_left _ x.size)) _,?_⟩
  simp only [joinRows,List.length_append]
  exact Nat.le_trans (Nat.add_le_add x.size y.size)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

theorem append_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => appendCost (f N) (g N) :=
  ((p.plus q).plus ((constant 3).times p)).plus (constant 5)

structure ForestSize (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (n : Nat) : Prop where
  vertices : I.vertices.length ≤ n
  plan : PlanSize b n
  links : b.H.length+fs.length ≤ n
  blocks : (fs.length+1)*I.vertices.length ≤ n

omit [DecidableEq V] in
theorem ForestSize.frames (w : ForestSize I b fs n) : fs.length ≤ n :=
  Nat.le_trans (Nat.le_add_left ..) w.links

omit [DecidableEq V] in
theorem ForestSize.rerouted (w : ForestSize I b fs n) (sub : es.length+fs.length ≤ n) :
    ForestSize I (reroute b es) fs n :=
  ⟨w.vertices,⟨Nat.le_trans (Nat.le_add_right ..) sub,w.plan.gaps,w.plan.rounds⟩,sub,w.blocks⟩

def pruneAt (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) :=
  let w := Wood.Measure.complete I b.H fs
  let c := blockList I fs s
  let a := Wood.Measure.evaluate j I w.out c flags xs xs.length
  (⟨a.out,w.work+setupWork fs.length I.vertices.length+a.work+4*(xs.length+1)⟩ : Result _)

theorem prune_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) :
    (pruneAt I b fs s j xs flags).out =
      ((finish I b.H fs).survivors flags xs,
       Wood.plan I (finish I b.H fs) (blockList I fs s) flags xs) := by
  simp only [pruneAt,Wood.Measure.evaluate_eq,Wood.Measure.complete_eq,Wood.survivors,Wood.plan]

def pruneCost (n j : Nat) :=
  completeCost n+setupWork n n+Wood.Measure.limit n j+4*(n+1)

theorem prune_le (w : ForestSize I b fs n) (hx : xs.length ≤ n)
    (hs : flags.length ≤ n) (s : State V) (j : Nat) :
    let a := pruneAt I b fs s j xs flags
    a.out.1.length ≤ n ∧ a.out.2.length ≤ n ∧ a.work ≤ pruneCost n j := by
  have sz : Wood.Measure.Fits I b.H b.H fs n :=
    ⟨w.vertices,w.frames,w.links,w.plan.paths,w.blocks⟩
  have d := sz.sizes b.H s
  have sz' : Sizes I (Wood.Measure.complete I b.H fs).out (blockList I fs s) flags n :=
    ⟨d.vertices,d.links,d.blocks,hs⟩
  have h := Wood.Measure.evaluate_spec sz' hx j
  have k : setupWork fs.length I.vertices.length ≤ setupWork n n :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ w.frames))
      (Nat.succ_le_succ w.vertices)) _
  exact ⟨h.2.1,h.2.2.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Wood.Measure.complete_le w.vertices w.frames w.plan.paths) k) h.2.2.2)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hx))⟩

theorem prune_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => pruneCost (f N) (g N) :=
  let u := p.plus (constant 1)
  let a := (((constant 18).times u).times u).plus (constant 8)
  (((complete_poly p).plus a).plus (Wood.Measure.limit_poly p q)).plus ((constant 4).times u)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
