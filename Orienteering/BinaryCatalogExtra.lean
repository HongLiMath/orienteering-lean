import Orienteering.BinaryCatalogByPair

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

open Refine Discount.Carve.Band.Boundary.Generate

def extra (par : Parameters) (T : Tables V) (k : Nat) (orig : V) (p q a : Fraction) :=
  let n := T.vertices.length
  let w := Windows.precision par n k
  let fs := scans par T k orig p q a
  let ds := enumerate T.vertices (2*par.M)
  let z := many (fun e : V × V => byPair T k w orig e.1 e.2 q a fs.out ds.out) (pairs T.vertices)
  (⟨z.out,fs.work+ds.work+z.work+24*(n*n+n+1)⟩ : Eval _)

def extraCost (par : Parameters) (k n : Nat) :=
  let m := 2*par.M
  let w := Windows.precision par n k
  let c := scansBound par n
  scansCost par k n+wordCost n m+
    manyCost (n*n) (byPairCost k w n m c) (listBound n m*c)+24*(n*n+n+1)

theorem extra_spec (d : Data k T I B) (gp : Holds k p g) (bp : Holds k q β)
    (rp : Holds k a ρ) (par : Parameters) (orig : V) (nn : 0 ≤ β) :
    let r := extra par T k orig p q a
    r.out = extraPorts par I orig g β ρ nn ∧ r.work ≤ extraCost par k I.vertices.length := by
  obtain ⟨h,t,c⟩ := scans_spec d gp bp rp par orig nn
  obtain ⟨e,z⟩ := enumerate_eq I.vertices (2*par.M)
  obtain ⟨eq,b,_⟩ := many_of (Strip.pair_size I) (fun xy _ =>
    by_pair d bp rp h c (2*par.M) orig xy.1 xy.2)
  simp only [extra,d.vertices,e]
  exact ⟨paired_eq eq,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t z) b) _⟩

end Catalog

end Orienteering.Binary
