import Orienteering.BinaryCatalogScan

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}
variable {lo hi : Strip.State V} {w₀ : Nat} {D : List V}

theorem many_of {X Y Z : Type} {P : Y → Z → Prop} {f : X → Eval (List Y)} {r : X → List Z}
    {ls : List X} (e : ls.length ≤ n)
    (z : ∀ x ∈ ls, Paired P (f x).out (r x) ∧ (f x).work ≤ c ∧ (r x).length ≤ m) :
    Paired P (many f ls).out (ls.flatMap r) ∧
      (many f ls).work ≤ manyCost n c m ∧ (ls.flatMap r).length ≤ n*m := by
  obtain ⟨s,t,l⟩ := many_spec z
  exact ⟨s,Nat.le_trans t (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _),
    Nat.le_trans l (Nat.mul_le_mul_right _ e)⟩

def scans (par : Parameters) (T : Tables V) (k : Nat) (orig : V) (p q a : Fraction) :=
  let n := T.vertices.length
  let gs := Windows.enumerateGuesses T.vertices par
  let states := stateList T.vertices
  let z := many (fun e : V × V =>
    many (fun lo => many (fun hi =>
      many (scan par T k n orig e.1 e.2 p q a lo hi) gs.out) states) states)
    (pairs T.vertices)
  (⟨z.out,gs.work+z.work+48*(Strip.space n+1)⟩ : Eval _)

def scansCost (par : Parameters) (k n : Nat) :=
  let x := guessesBound par.M par.U n
  let u := Strip.space n
  let t := scanBound par n
  let a := manyCost x (scanCost par k n) t
  let b := manyCost u a (x*t)
  let c := manyCost u b (u*(x*t))
  Windows.enumerationCost par n+manyCost (n*n) c (u*(u*(x*t)))+48*(u+1)

theorem scans_spec (d : Data k T I B) (gp : Holds k p g) (bp : Holds k q β)
    (rp : Holds k a ρ) (par : Parameters) (orig : V) (nn : 0 ≤ β) :
    let r := scans par T k orig p q a
    let n := I.vertices.length
    let f := allScans par I orig g β ρ nn
    Paired (Forest.Flags (Windows.precision par n k)) r.out f ∧
      r.work ≤ scansCost par k n ∧ f.length ≤ scansBound par n := by
  obtain ⟨gs,t,_⟩ := Windows.enumeration I par
  have s := Strip.states_le I
  have h := many_of (Strip.pair_size I) (fun e _ =>
    many_of s (fun lo _ => many_of s (fun hi _ =>
      many_of (guesses_count I par.M par.U) (fun w m =>
        scan_spec (par:=par) (guess:=w) d gp bp rp orig e.1 e.2 nn lo hi ((guess_mem I).mp m)))))
  simp only [scans,d.vertices,gs]
  exact ⟨h.1,Nat.add_le_add_right (Nat.add_le_add t h.2.1) _,h.2.2⟩

end Catalog

end Orienteering.Binary
