import Orienteering.BinaryFieldPrepare

namespace Orienteering.Binary

namespace Plain
open Bits Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Param
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A : V → Bool} {orig u v z : V}
    {π : Fraction × Fraction} {θ : Rat × Rat} {zs₀ : List (Fraction × Fraction)}
    {js : List Forest.InputJob} {ps : List Param.Job}

def stationary (V : Type) : Evaluation.Motion V := ⟨[],[],[]⟩

theorem static_size (V : Type) : Evaluation.SmallMotion (stationary V) 0 :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h)⟩

def pair (T : Tables V) (k b m : Nat) (u v : V) (q : Fraction) (ok : ∃ I B, Data k T I B)
    (π : Fraction × Fraction) :=
  let r := Forest.both T k b [u,v] π
  let x := Movement.Bundle.mk π r.out (stationary V)
  let y := Reserves.candidates T k 1 0 64 m 1 4 k b ok (plainPlan u v) q q (fun _=>false) x
  (⟨y.out,r.work+y.work+8⟩ : Eval _)

def pairCost (n k b m : Nat) :=
  Forest.bothCost k b+Reserves.candidatesCost n k 1 0 64 m 1 4 k b+8

theorem pair_spec (d : Data k T I B) (ok : ∃ I B, Data k T I B)
    (s : Holds k q η) (f : 2 ≤ k) (u v : V) (e : Forest.Two b π θ)
    (lo : 0 ≤ θ.1) (hi : 0 ≤ θ.2) (m : Nat) :
    let z := pair T k b m u v q ok π
    let x := Evaluation.useMotion I (terminals u v) (plainPlan u v) (bareScheme η)
      θ.1 θ.2 η 64 m (stationary V)
    z.out = x.out ∧ z.work ≤ pairCost I.vertices.length k b m ∧
    x.out.length ≤ Evaluation.useRate I.vertices.length 1 0 64 m 1 4 := by
  have pl : Evaluation.PlanSize (plainPlan u v) 1 := ⟨Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨h,t⟩ := Forest.both_spec d (Fields.terminal_flags f u v) e
  let x := Movement.Bundle.mk π (Forest.both T k b [u,v] π).out (stationary V)
  obtain ⟨r,c⟩ := Reserves.candidates_spec (z:=x) (cfg:=bareScheme η)
    d ok h lo hi s s pl (static_size V) 64 m
  have y := Evaluation.use_motion_le I (terminals u v) (bareScheme η)
    lo hi pl (static_size V) η 64 m
  exact ⟨r,Nat.add_le_add_right (Nat.add_le_add t c) _,y.size⟩

end Plain

end Orienteering.Binary
