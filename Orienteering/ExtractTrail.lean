import Orienteering.Units

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {src dst : List V} {v : V} {ps : List (V × V)}


structure Extract (V : Type) where
  sink : V
  trail : List (V × V)
  rest : List (V × V)

def extract (dst : List V) (x : V) (es : List (V × V)) : Nat → Extract V
  | 0 => ⟨x,[],es⟩
  | n+1 =>
    if x ∈ dst then ⟨x,[],es⟩ else
    match outgoing x es with
    | none => ⟨x,[],es⟩
    | some a =>
      let r := extract dst a.2 (es.erase a) n
      ⟨r.sink,a :: r.trail,r.rest⟩

theorem extract_spec (h : Units (x :: src) dst es) (fuel : es.length < n) :
    let a := extract dst x es n
    a.sink ∈ dst ∧ Trail x a.sink a.trail ∧
      (a.trail ++ a.rest).Perm es ∧ Units src (dst.erase a.sink) a.rest := by
  induction n generalizing x es with
  | zero => omega
  | succ n ih =>
    rw [extract]
    by_cases m : x ∈ dst
    · rw [if_pos m]; exact ⟨m,.nil _,.refl _,h.stop m⟩
    obtain ⟨y,eq,mem⟩ := h.outgoing m
    rw [if_neg m,eq]
    have len := (List.perm_cons_erase mem).length_eq
    rw [List.length_cons] at len
    obtain ⟨a,p,s,k⟩ := ih (h.travel mem) (by omega)
    exact ⟨a,.cons p,(s.cons _).trans (List.perm_cons_erase mem).symm,k⟩

structure Trip (V : Type) where
  src : V
  dst : V
  arcs : List (V × V)

def decompose (es : List (V × V)) (dst : List V) : List V → List (Trip V)
  | [] => []
  | x :: src =>
    let a := extract dst x es (es.length+1)
    ⟨x,a.sink,a.trail⟩ :: decompose a.rest (dst.erase a.sink) src

def arcs (ts : List (Trip V)) := ts.flatMap Trip.arcs

structure Assignment (src dst : List V) (es : List (V × V)) (ts : List (Trip V)) : Prop where
  froms : ts.map Trip.src = src
  tos : (ts.map Trip.dst).Perm dst
  paths : ∀ t ∈ ts, Trail t.src t.dst t.arcs
  used : ∃ left, (arcs ts ++ left).Perm es

theorem assignment (h : Units src dst es) (len : src.length = dst.length) :
    Assignment src dst es (decompose es dst src) := by
  induction src generalizing es dst with
  | nil =>
    have eq : dst = [] := List.length_eq_zero_iff.mp len.symm
    subst dst
    exact ⟨rfl,.nil,by simp [decompose],es,.refl _⟩
  | cons x src ih =>
    let a := extract dst x es (es.length+1)
    obtain ⟨m,p,s,k⟩ := extract_spec h (Nat.lt_succ_self _)
    have size : src.length = (dst.erase a.sink).length := by
      rw [List.length_erase_of_mem m]
      rw [List.length_cons] at len
      omega
    obtain ⟨fr,to',paths,rest,perm⟩ := ih k size
    rw [decompose]
    refine ⟨?_,?_,?_,rest,?_⟩
    · simp only [List.map_cons,fr]
    · exact (to'.cons _).trans (List.perm_cons_erase m).symm
    · exact List.forall_mem_cons.mpr ⟨p,paths⟩
    · simp only [arcs,List.flatMap_cons,List.append_assoc]
      exact (perm.append_left _).trans s

end Orienteering.Discount
