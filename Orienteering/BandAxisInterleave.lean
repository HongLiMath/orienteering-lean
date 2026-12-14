import Orienteering.BandAxisHandoff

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


def interleave (v : Motion V) (ts us : List (Trip V)) :=
  let a := extendBy v.first ts
  let b := extendBy v.last us
  let out : Motion V := ⟨v.first++arcs ts,v.last++arcs us,a.out++v.steps++b.out⟩
  (⟨out,a.work+b.work+16*(v.first.length+v.last.length+weight ts+weight us+
    a.out.length+v.steps.length+1)⟩ : Result _)

def interCap (k h K : Nat) := k+h+(h+K+k+(h+K))

def interCost (k h K : Nat) :=
  let q := 1+K*extendRate (k+h)
  q+q+16*(k+k+(h+2*K)+(h+2*K)+(h+K)+k+1)

omit [DecidableEq V] in
theorem inter_le (a : SmallMotion u₁ k)
    (l₁ : ts.length ≤ K) (l₂ : (arcs ts).length ≤ h)
    (r₁ : us.length ≤ K) (r₂ : (arcs us).length ≤ h) :
    (interleave u₁ ts us).work ≤ interCost k h K ∧
    SmallMotion (interleave u₁ ts us).out (interCap k h K) := by
  have l := Nat.add_le_add a.first l₂
  have r := Nat.add_le_add a.last r₂
  have p := Nat.le_trans (put_size u₁.first ts) (Nat.add_le_add l₂ l₁)
  have q := Nat.le_trans (put_size u₁.last us) (Nat.add_le_add r₂ r₁)
  have d := a.steps
  constructor
  · have f := Nat.le_trans (extend_le l) (Nat.add_le_add_left (Nat.mul_le_mul_right _ l₁) _)
    have g := Nat.le_trans (extend_le r) (Nat.add_le_add_left (Nat.mul_le_mul_right _ r₁) _)
    refine Nat.add_le_add (Nat.add_le_add f g) (Nat.mul_le_mul_left 16 ?_)
    simp only [weight,extend_eq]
    omega
  · simp only [interleave,extend_eq]
    have i : k+h ≤ interCap k h K := Nat.le_add_right ..
    refine ⟨?_,?_,?_,?_⟩
    · simp only [List.length_append]; exact Nat.le_trans l i
    · simp only [List.length_append]; exact Nat.le_trans r i
    · simp only [List.length_append]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add p d) q) (Nat.le_add_left ..)
    · exact Payload.append (Payload.append (Payload.mono (Payload.put_bound _ _) (Nat.le_trans l i))
        (Payload.mono a.paths (Nat.le_trans (Nat.le_add_right ..) i)))
        (Payload.mono (Payload.put_bound _ _) (Nat.le_trans r i))

theorem inter_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) (K : Nat) :
    Poly (fun N => interCost (f N) (g N) K) ∧ Poly (fun N => interCap (f N) (g N) K) := by
  have x := (constant 1).plus ((constant K).times (extend_rate_poly (p.plus q)))
  have y := q.plus (constant (2*K))
  have z := q.plus (constant K)
  exact ⟨(x.plus x).plus ((constant 16).times
    ((((((p.plus p).plus y).plus y).plus z).plus p).plus (constant 1))),
    (p.plus q).plus ((z.plus p).plus z)⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
