import Orienteering.RecoveryOpen

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

/-- A circulation is stored as an association list. During the
unwinding of a contraction we evaluate the net once. -/
def readEntries : List (E × Rat) → E → Rat
  | [] => fun _ => 0
  | (e,t)::ls => put e t (readEntries ls)

def perEdge (n j : Nat) := j+16*n+38

def buildCycle (j : Nat) (ends : E → V × V) : List E → Result (Option (List (E × Rat)))
  | [] => ⟨none,1⟩
  | e::es =>
    let u := (ends e).1
    let v := (ends e).2
    if u = v then ⟨some [(e,1)],2*j+12⟩ else
    let p := buildCycle (j+8) (contract ends u v) es
    let t := p.out.map (fun d => (e,net ends es (readEntries d) v)::d)
    ⟨t,2*j+14 + es.length*perEdge es.length j + p.work⟩

theorem cycle_eq (j : Nat) (ends : E → V × V) (es : List E) :
    (buildCycle j ends es).out.map readEntries = cycle ends es := by
  induction es generalizing ends j with
  | nil => rfl
  | cons e es ih =>
    rw [buildCycle,cycle]
    dsimp only
    split
    · rfl
    rw [← ih (j+8)]
    cases (buildCycle (j+8) (contract ends (ends e).1 (ends e).2) es).out <;> rfl

theorem storage (j : Nat) (ends : E → V × V) (es : List E) :
    ∀ d ∈ (buildCycle j ends es).out, d.length ≤ es.length := by
  induction es generalizing ends j with
  | nil => simp [buildCycle]
  | cons e es ih =>
    rw [buildCycle]
    dsimp only
    split
    · simp
    intro d md
    cases h : (buildCycle (j+8) (contract ends (ends e).1 (ends e).2) es).out with
    | none => simp [h] at md
    | some b =>
      simp [h] at md
      subst d
      rw [List.length_cons,List.length_cons]
      exact Nat.succ_le_succ (ih _ _ b h)

end Orienteering.Discount.Recovery.Rounding
