import Orienteering.BandGenerate

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

abbrev Pairs (V : Type) := List (V × V)

def translate (x y : V) : Pairs V → Result (Pairs V)
  | [] => ⟨[(x,y)],4⟩
  | (u,v)::qs =>
    let p := translate x u qs
    ⟨(v,y)::(v,u)::p.out,p.work+7⟩

theorem translate_eq (x y : V) (qs : Pairs V) :
    (translate x y qs).out = requests x y qs ∧
      (translate x y qs).work = qs.length*7+4 := by
  induction qs generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons e qs ih =>
    obtain ⟨u,v⟩ := e
    simp only [translate,requests,(ih u).1,(ih u).2,List.length_cons,Nat.add_mul,true_and]

def sheet (ss : List (Pairs V)) (e : V × V) :
    Result ((V × V) × List (Pairs V)) :=
  let p := walk (translate e.1 e.2) ss
  ⟨(e,p.out),p.work+3⟩

def perSheet (k n : Nat) := listBound (n*n) k * (k*7+4+2)+1+3

theorem sheet_eq (I : Instance V) (e : V × V) (k : Nat) :
    (sheet (choices I k) e).out = (e,demands I e.1 e.2 k) ∧
    (sheet (choices I k) e).work ≤ perSheet k I.vertices.length := by
  constructor
  · simp only [sheet,walk_out,demands,(translate_eq ..).1]
  have max : (choices I k).length ≤ listBound (I.vertices.length*I.vertices.length) k := by
    unfold choices
    rw [← pairs_size]
    exact words_size ..
  have each : ∀ qs ∈ choices I k, (translate e.1 e.2 qs).work ≤ k*7+4 := by
    intro qs m
    rw [(translate_eq ..).2]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Landmark.word_length m)) (Nat.le_refl _)
  exact Nat.add_le_add (Nat.le_trans (walk_work _ _ each)
    (Nat.add_le_add (Nat.mul_le_mul_right _ max) (Nat.le_refl _))) (Nat.le_refl _)

theorem sheet_poly (k : Nat) : Poly (perSheet k) :=
  (((list_poly (input.times input) k).times (constant (k*7+4+2))).plus
    (constant 1)).plus (constant 3)

structure Tables (V : Type) where
  full : List (Pairs V)
  inner : List ((V × V) × List (Pairs V))

/-- Construct the common reversal lists just once. Translate them
for the outer endpoints and for each possible inner endpoint pair. -/
def prepare (I : Instance V) (x y : V) (k : Nat) : Result (Tables V) :=
  let pairs := productRows Prod.mk I.vertices I.vertices
  let ss := enumerate pairs.out k
  let first := sheet ss.out (x,y)
  let rest := walk (sheet ss.out) pairs.out
  ⟨⟨first.out.2,rest.out⟩,pairs.work+ss.work+first.work+rest.work+8⟩

theorem prepare_eq (I : Instance V) (x y : V) (k : Nat) :
    (prepare I x y k).out =
      ⟨demands I x y k,(pairsOf I.vertices I.vertices).map
        (fun e => (e,demands I e.1 e.2 k))⟩ := by
  have p : (productRows Prod.mk I.vertices I.vertices).out = pairsOf I.vertices I.vertices :=
    (product_eq ..).1
  have q : (enumerate (pairsOf I.vertices I.vertices) k).out = choices I k :=
    (enumerate_eq ..).1
  simp only [prepare,p,q,walk_out,(sheet_eq ..).1]

end Generate

end Orienteering.Discount.Carve.Band.Boundary
