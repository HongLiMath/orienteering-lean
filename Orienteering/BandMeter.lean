import Orienteering.GrowthRun
import Orienteering.Asymptotics

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

/- The work field counts list traversal, tests, tuple construction,
vertex comparisons, table queries and rational arithmetic. A leaf
instruction below is a bounded block of these operations. Input
distances, prizes and permanent flags are supplied as tables. -/
structure Result (U : Type) where
  out : U
  work : Nat

def walk (f : U → Result W) : List U → Result (List W)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let p := f x
    let q := walk f xs
    ⟨p.out :: q.out, p.work + q.work + 2⟩

theorem walk_out (f : U → Result W) (xs : List U) :
    (walk f xs).out = xs.map (fun x => (f x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [walk,ih,List.map_cons]

theorem walk_work (f : U → Result W) (xs : List U)
    (b : ∀ x ∈ xs, (f x).work ≤ m) :
    (walk f xs).work ≤ xs.length*(m+2)+1 := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp b
    specialize ih tail
    simp only [walk,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

structure Entry (V : Type) where
  root : V
  fixed : Bool
  cash : Rat
  age : Rat

structure Board (V : Type) where
  roots : List V
  live : List V
  data : List (V × Entry V)

variable [DecidableEq V] {b : Board V}

def find (x : V) : List (V × Entry V) → Result (Entry V)
  | [] => ⟨⟨x,false,0,0⟩,2⟩
  | (y,r)::rs => if x = y then ⟨r,3⟩ else
      let z := find x rs
      ⟨z.out,z.work+3⟩

def member (x : V) : List V → Result Bool
  | [] => ⟨false,1⟩
  | y::ys => if x = y then ⟨true,2⟩ else
      let z := member x ys
      ⟨z.out,z.work+2⟩

theorem member_iff (x : V) (vs : List V) : (member x vs).out ↔ x ∈ vs := by
  induction vs with
  | nil => simp [member]
  | cons y ys ih =>
    rw [member]
    split <;> simp_all

theorem member_work (x : V) (vs : List V) :
    (member x vs).work ≤ 2*vs.length+1 := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [member,List.length_cons]
    split <;> dsimp only <;> omega

theorem find_work (x : V) (rs : List (V × Entry V)) :
    (find x rs).work ≤ 3*rs.length+2 := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons v rs ih =>
    obtain ⟨y,r⟩ := v
    rw [find,List.length_cons]
    split <;> dsimp only <;> omega

def Board.state (b : Board V) : State V :=
  ⟨b.roots,b.live,fun x => (find x b.data).out.root,fun x => (find x b.data).out.fixed,
    fun x => (find x b.data).out.cash, fun x => (find x b.data).out.age⟩

def fill (I : Instance V) (rs ls : List V) (f : V → Result (Entry V)) :=
  let tab := walk (fun x => let r := f x; (⟨(x,r.out),r.work+1⟩ : Result _)) I.vertices
  (⟨⟨rs,ls,tab.out⟩,tab.work+1⟩ : Result (Board V))

omit [DecidableEq V] in
theorem fill_bound (I : Instance V) (rs ls : List V) (f : V → Result (Entry V))
    (b : ∀ x, (f x).work ≤ m) :
    (fill I rs ls f).out.data.length = I.vertices.length ∧
    (fill I rs ls f).work ≤ I.vertices.length*(m+3)+2 := by
  unfold fill
  dsimp only
  constructor
  · rw [walk_out,List.length_map]
  exact Nat.add_le_add_right (walk_work _ _ (m:=m+1)
    (fun x _ => Nat.add_le_add_right (b x) 1)) 1

theorem fill_entry (I : Instance V) (rs ls : List V) (f : V → Result (Entry V))
    (x : V) : (find x (fill I rs ls f).out.data).out = (f x).out := by
  simp only [fill,walk_out]
  have h := I.complete x
  generalize I.vertices = vs at h ⊢
  induction vs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.map_cons,find]
    split
    · next e => rw [e]
    · exact ih (by simp only [List.mem_cons] at h; grind)

end Orienteering.Growth.Meter
