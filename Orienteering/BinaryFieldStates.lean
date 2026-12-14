import Orienteering.BinaryFieldNumberProof

namespace Orienteering.Binary

namespace Fields
open Bits Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search (Evaluation.Request)
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A φ : V → Bool} {orig u v z : V}
    {test : V → Eval Bool} {rs : List Fraction} {prices : List Rat}
    {us : List (List V)} {fs : List (V → Bool)}
open Discount
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {cfg : Landmarks.Config} {g : Landmarks.Guess V} {β : Rat} {r : Fraction}
variable {d e : Nat}
open Landmarks (settingFor)

def states (T : Tables V) (k m j : Nat) (orig v : V) (z : Numbers) :=
  let n := T.vertices.length
  let b := borderList T k orig v
  let h := extended T k m j orig z.rad z.width z.top z.mesh
  let f := cuts T k (Accuracy.times n) orig z.rad z.lim z.step
  let p := h.out ++ f.out
  (⟨(p,b.out++p),b.work+h.work+f.work+8*(b.out.length+h.out.length+1)⟩ : Eval _)

def statesCost (cfg : Landmarks.Config) (n k : Nat) :=
  borderCost k+extendedCost k n (cfg.ticks n) cfg.k+cutsCost k n (Accuracy.times n)+
    8*(Strip.space n+cfg.newPorts n+1)

theorem states_spec {z₀ : Numbers} (a₀ : Data k T I B) (h : Correct k I R cfg z₀)
    (orig v : V) :
    let n := I.vertices.length
    let z := states T k (cfg.ticks n) cfg.k orig v z₀
    z.out.1 = (cfg.draft I orig v R).extraPorts ∧
    z.out.2 = (cfg.wholeBook I orig v R).ports ∧ z.work ≤ statesCost cfg n k := by
  obtain ⟨b,w⟩ := a₀.border_spec orig v
  obtain ⟨x,t⟩ := extended_spec a₀ h.rad h.width h.top h.mesh h.ticks h.pins orig
  have f := h.pins
  obtain ⟨y,u⟩ := cuts_spec a₀ h.rad h.lim h.step h.ordinary (by omega) orig
  have l : (borders I orig v).length ≤ Strip.space I.vertices.length := by
    rw [borders,List.length_map]
    exact Strip.states_le I
  simp only [states,a₀.vertices,b,x,y]
  exact ⟨rfl,rfl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w t) u)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.add_le_add l (cfg.new_count I orig R))))⟩

end Fields

end Orienteering.Binary
