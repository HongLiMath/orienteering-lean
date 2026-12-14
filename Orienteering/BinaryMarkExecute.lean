import Orienteering.BinaryMarkPrefer

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

def execute (z : Input V) (k b j : Nat) (u v : V) (ys : List V) :=
  let qs := Landmark.requests u v ys
  let f := charges z k b
  let log := scan z k b true [] qs
  let ts := Landmark.hits log.out
  let H := arcs ts
  let l := scan z k b false H (Landmark.served ts)
  let a := scan z k b false H (Landmark.misses log.out)
  let full := scan z k b false [] qs
  let first := Landmark.paired ts (Landmark.hits l.out)
  let other := Landmark.tour u v (Landmark.insertTrips log.out (Landmark.hits a.out))
  let g := prefer z.table k (weightWidth k b) (Evaluation.frameRoom k) (limit k j) f.out.2 first other
  let last := Landmark.tour u v (Landmark.hits full.out)
  let work := f.work+log.work+l.work+a.work+full.work+g.work+128*(limit k j+j+1)
  (⟨(g.out,last),work⟩ : Eval _)

def executeCost (k b n j : Nat) :=
  let c := scanCost k b n (j*k) j
  chargesCost k b+c+c+c+c+preferCost k (weightWidth k b) (Evaluation.frameRoom k) (limit k j)+
    128*(limit k j+j+1)

theorem execute_spec (u v : V) (h : Ready k b z₀ I (Landmark.mark d (route u v ys)))
    (len : ys.length+1 ≤ j) :
    let out := (Landmark.execute I d u v ys).1
    let f := execute z₀ k b j u v ys
    f.out = out ∧ f.work ≤ executeCost k b I.vertices.length j ∧
      (arcs out.1).length ≤ limit k j ∧ (arcs out.2).length ≤ limit k j := by
  let x := Landmark.mark d (route u v ys)
  have t : (Landmark.requests u v ys).length ≤ j := by rw [Landmark.req_count];exact len
  obtain ⟨_,f,c,n⟩ := charges_spec h
  obtain ⟨a,e,s⟩ := pass_lengths h.data x t
  have nil : ([] : List (V × V)).length ≤ j*k := Nat.zero_le _
  obtain ⟨w,r⟩ := scan_spec h true nil t
  obtain ⟨y,p⟩ := scan_spec h false s a
  obtain ⟨z,q⟩ := scan_spec h false s e
  obtain ⟨m,g⟩ := scan_spec h false nil t
  obtain ⟨aa,bb,cc⟩ := options_size h.data x u v t
  obtain ⟨b₀,j₀,t₀⟩ := prefer_spec h.data f n aa bb
  unfold x at y z b₀
  simp only [execute,Landmark.execute,w,y,z,m,b₀]
  exact ⟨True.intro,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add c r) p) q) g) j₀) _,t₀,cc⟩

end Marks

end Orienteering.Binary
