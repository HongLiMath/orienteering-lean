import Orienteering.BandAxisPatchTour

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


/-- Both walks are evaluated. Each reward calculation tests membership
along the walk once for each vertex of the instance. -/
def offerWalk (I : Instance V) (b : Completion.Plan V) (j : Nat) (xs : List V) (es : Pairs V) :=
  let a := patched I b j es
  let c := throughChord I b.x b.y b.H es
  let paid := value I xs
  let z := if 0 < b.gaps.length ∧ paid ≤ reward I b.x b.y c.out ∧
      (paid ≤ reward I b.x b.y a.out →
        length I b.x b.y c.out ≤ length I b.x b.y a.out) then c.out else a.out
  let got := reward I b.x b.y z
  let u : DP.Arc V := ⟨b.i,b.j,b.x::z,if paid ≤ got then paid else got,
    length I b.x b.y z + I.d b.a b.x - I.d b.a b.y,0⟩
  let scans := xs.length+b.gaps.length+a.out.length+c.out.length+8
  (⟨u,a.work+c.work+(I.vertices.length+1)*(32*scans)⟩ : Result _)

theorem offer_eq (I : Instance V) (b : Completion.Plan V) (j : Nat) (xs : List V) (es : Pairs V) :
    (offerWalk I b j xs es).out = b.offer I xs es := by
  simp only [offerWalk,through_eq,patched_eq,Plan.offer,Plan.choose]

def offerCost (n j : Nat) :=
  patchCost n j+chordWork n+(n+1)*(32*(n+n+2*tourRoom n+2*(n+2*(n+1))+8))

theorem offer_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (cb : PlanSize b n) (hx : xs.length ≤ n) (j : Nat) :
    (offerWalk I b j xs es).work ≤ offerCost n j := by
  have w := patched_le hi len cb j
  have ct : (throughChord I b.x b.y b.H es).out.length ≤ 2*(n+2*(n+1)) := by
    rw [through_eq]
    exact Nat.le_trans (Gap.joined_size ..) (Nat.mul_le_mul_left _
      (Nat.add_le_add cb.paths (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))))
  exact Nat.add_le_add (Nat.add_le_add w.1 (through_le hi len cb.paths _ _))
    (Nat.mul_le_mul (Nat.succ_le_succ hi) (Nat.mul_le_mul_left 32
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hx cb.gaps) w.2) ct) 8)))

theorem offer_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => offerCost (f N) (g N) := by
  have a := patched_poly p q
  have h := p.plus (constant 1)
  have d := (constant 2).times (p.plus ((constant 2).times h))
  have c := ((((p.plus p).plus ((constant 2).times a.2)).plus d).plus (constant 8))
  exact (a.1.plus (chord_work_poly p)).plus (h.times ((constant 32).times c))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
