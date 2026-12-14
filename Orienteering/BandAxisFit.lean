import Orienteering.BandAxisSeparate

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

theorem Windows.fit (h : Windows c I a s.x s.y s.g vs bs ps es n)
    (dh : s.D = c.D) (hh : s.H = c.H)
    (ok : Preserved I J a s.x s.y s.p vs bs) (mark : roots ps ⊆ w.anchors) :
    let d := board s J ⟨w.anchors,w.fine,ps⟩
    PartsFit J w.fixed w.anchors s.p s.g ((c.K:Rat)*s.g) ((c.C:Rat)*s.g)
      (I.vertices.length+1) d es ∧ d.units + d.transitions.length ≤ n := by
  induction h with
  | stop => exact ⟨.stop _ _,Nat.le_refl _⟩
  | @gap e ps ds l eq _ ih =>
    obtain ⟨fit,size⟩ := ih mark
    refine ⟨.gap ?_ fit,size⟩
    exact eq.trans (first_eq s J ⟨w.anchors,w.fine,ps⟩).symm
  | @win z ps h qs es ds l M R st sub side far _ ends small ord rev tail ih =>
    let w' : Guess V := ⟨w.anchors,w.fine,ps⟩
    let d := board s J w'
    have ms : h.pins ⊆ w.anchors := fun _ m => mark (List.mem_append.mpr (.inl m))
    obtain ⟨fit,size⟩ := ih (fun _ m => mark (List.mem_append.mpr (.inr m)))
    have agree := ok.agrees _ sub side
    obtain ⟨walks,service⟩ :=
      (st.serve J agree).serve w.anchors w.fixed ms (fun _ m => fixedAnchor m)
    have eq : beginAt s.y ps = d.start := (first_eq s J w').symm
    rw [eq,← dh,← hh] at service
    have cross := cross_groups (s := s) (w := w') ok sub
      (List.Subset.trans (root_subset ps) tail.contents.1) far service.near
    refine ⟨.win (R := R) service ?_ ?_ ?_ cross fit,?_⟩
    · intro e me
      rw [agree _ (ends e me).1 _ (ends e me).2]
      exact small _ me
    · exact transfer_order (fun e me => ok.axis _ (sub (ends e me).1)) ord
    · intro e me
      obtain ⟨u,v⟩ := ends _ me
      rw [ok.axis _ (sub u),ok.axis _ (sub v),agree _ u _ v]
      exact rev e me
    have first := service.size
    simp only [board,layout,Layout.units,Layout.groups,Layout.transitions,List.flatMap_append,
      List.length_append] at size ⊢
    omega

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
