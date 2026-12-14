import Orienteering.BinaryArmBoards

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {a₀ b₁ : V} {w : Nat} {inputs : List Fraction}

structure NetPair (V : Type) where
  pivot : V
  left : List (Program.Network V)
  right : List (Program.Network V)

def rawPanels (I : Instance V) (s t : V) (us : List V) :=
  us.map fun u => NetPair.mk u (networks I s u) (networks I u t)

def usePivot (T : Tables V) (k N : Nat) (s t : V) (p : NetPair V) :=
  let l := arm T N k s p.pivot p.left
  let r := arm T N k p.pivot t p.right
  let paths := l.out.map (fun xs => xs++[p.pivot]) ++ r.out.map (fun xs => p.pivot::xs)
  let cost := l.work+r.work+8*(N+2)*(l.out.length+r.out.length+1)
  (⟨paths,cost⟩ : Eval _)

def joinPivots (T : Tables V) (k N : Nat) (s t : V) : List (NetPair V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let z := usePivot T k N s t p
    let w := joinPivots T k N s t ps
    ⟨z.out++w.out,z.work+w.work+4*(z.out.length+1)⟩

def pivotWork (N b : Nat) :=
  let u := armCount N + armCount N + 1
  armWork N b + armWork N b + 8*(N+2)*u + 4*u

theorem Data.join_spec (h : Data b T I B) (s t : V) (us : List V) (sub : us ⊆ pivots I s t) :
    let N := I.vertices.length
    let z := joinPivots T b N s t (rawPanels I s t us)
    z.out = (play I (produce Calibration.choice I) s t us).out ∧
    z.work ≤ us.length*pivotWork N b+1 := by
  induction us with
  | nil => simp [rawPanels,joinPivots,play]
  | cons u us ih =>
    have m := sub (List.mem_cons_self (a := u))
    obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨e,w,p⟩ := h.arm_spec l.symm
    obtain ⟨f,v,q⟩ := h.arm_spec r
    obtain ⟨tail,c⟩ := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    let N := I.vertices.length
    have count := Nat.add_le_add_right (Nat.add_le_add p q) 1
    have pay := Nat.mul_le_mul_left (8*(N+2)) count
    have eq : rawPanels I s t (u::us) =
        ⟨u,networks I s u,networks I u t⟩::rawPanels I s t us := rfl
    constructor
    · simp only [eq,joinPivots,usePivot,e,f,tail,play]
      rfl
    · simp only [eq,joinPivots,usePivot,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul us.length]
      simp only [pivotWork] at c ⊢
      dsimp only [N] at pay
      omega


end Orienteering.Binary
