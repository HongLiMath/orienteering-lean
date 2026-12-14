import Orienteering.BandSearchGenerate

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Generate Meter Poly
variable {X Y Z T : Type} {i j k : Nat}

variable {w : Guess V}

def flag (w : Guess V) (x : V) : Meter.Result Bool :=
  let l := Meter.member x w.anchors
  let r := Meter.member x w.fine
  ⟨l.out || r.out,l.work+r.work+2⟩

theorem flag_eq (w : Guess V) (x : V) :
    (flag w x).out = w.fixed x := by
  apply Bool.eq_iff_iff.mpr
  simp [flag,member_iff,Guess.fixed,Carve.active,Refine.mark]

theorem flag_le (b : Bounded M U w) (x : V) :
    (flag w x).work ≤ 2*M + 2*U + 4 := by
  have := b.1
  have := b.2.1
  have := member_work x w.anchors
  have := member_work x w.fine
  unfold flag
  dsimp only
  omega

def scan (x : V) : List (Guess V) → Meter.Result (List (Guess V))
  | [] => ⟨[],1⟩
  | w::ws =>
    let f := flag w x
    let r := scan x ws
    ⟨if f.out then w::r.out else r.out,f.work+r.work+4⟩

theorem scan_eq (x : V) (ws : List (Guess V)) :
    (scan x ws).out = ws.filter (fun w => w.fixed x) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [scan,flag_eq,ih,List.filter_cons]

theorem scan_le (x : V) (ws : List (Guess V)) (ok : ∀ w ∈ ws, Bounded M U w) :
    (scan x ws).work ≤ ws.length*(2*M+2*U+8)+1 := by
  induction ws with
  | nil => simp [scan]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    have := flag_le a x
    have := ih b
    simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def prepare (I : Instance V) (s : Settings V) : Meter.Result (List (Guess V)) :=
  let p := generate I s.M s.U
  let q := scan s.x p.out
  ⟨q.out,p.work+q.work+3⟩

def setupCost (M U N : Nat) := cost M U N + (guessesBound M U N*(2*M+2*U+8)+1) + 3

theorem prepare_eq (I : Instance V) (s : Settings V) :
    (prepare I s).out = active s I ∧
    (prepare I s).work ≤ setupCost s.M s.U I.vertices.length := by
  simp only [prepare,(generate_eq ..).1,scan_eq,active]
  refine ⟨trivial,Nat.add_le_add (Nat.add_le_add (generate_eq ..).2 ?_) (Nat.le_refl _)⟩
  exact Nat.le_trans (scan_le _ _ (fun w m => (guess_mem I).mp m))
    (Nat.add_le_add (Nat.mul_le_mul_right _ (guesses_count ..)) (Nat.le_refl _))

theorem setupCost_poly (M U : Nat) : Poly (setupCost M U) :=
  ((cost_poly M U).plus (((guesses_poly M U).times (constant (2*M+2*U+8))).plus
    (constant 1))).plus (constant 3)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
