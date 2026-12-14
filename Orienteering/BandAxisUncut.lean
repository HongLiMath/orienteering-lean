import Orienteering.BandAxisPayVia

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}

variable {D : DP.Labels (Node V m)} {net : Program.Network (Node V m)}
  {menu : List (DP.Slot (Node V m))} {chosen : List (DP.Arc (Node V m))}
  {cols : List (Column (Node V m))} {ref fee price₁ price₂ : Rat}
  {book : Book (Node V m)} {lo hi : Strip.State V}

variable {q q' w w' price price' ref' fee' : Rat} {p : Nat}
  {arc : DP.Arc V} {menu₁ menu₂ : List (DP.Slot V)}

variable {c : Parameters} {g β ρ : Rat} {nn : 0 ≤ β} {d₀ : Draft V}
  {o : List V} {BK : Book V}

variable {d' : Draft (Node V m)} {ε save : Rat}

variable {cs ds : List (Column (Node V m))} {save' : Rat} {xs ys : List V}


omit [DecidableEq V] in
theorem no_cross (big : 6*R < I.d a y - I.d a x)
    (sub : List.IsInfix vs ((xs++[x])++y::ys)) (small : Strip.Small I a R vs) :
    List.IsInfix vs (xs++[x]) ∨ List.IsInfix vs (y::ys) := by
  obtain ⟨pre,post,eq⟩ := sub
  rcases List.append_eq_append_iff.mp eq with ⟨ss,a,b⟩|⟨ss,a,b⟩
  · exact .inl ⟨pre,ss,a.symm⟩
  rcases List.append_eq_append_iff.mp a with ⟨ds,c,d⟩|⟨ds,c,d⟩
  · subst vs
    by_cases nil : ds = []
    · subst ds
      exact .inr ⟨[],post,by simpa using b.symm⟩
    cases ss with
    | nil => exact .inl ⟨pre,[],by simpa using c.symm⟩
    | cons v ss =>
      rw [List.cons_append] at b
      obtain rfl := (List.cons.inj b).1
      have endAt : ∃ ns, ds = ns++[x] := by
        rcases List.append_eq_append_iff.mp c.symm with ⟨ts,h,l⟩|⟨ts,h,l⟩
        · exact ⟨_,l⟩
        cases ts with
        | nil => exact ⟨[],by simpa using l.symm⟩
        | cons =>
          simp only [List.cons_append,List.cons.injEq] at l
          simp at l
          grind
      obtain ⟨ns,rfl⟩ := endAt
      have s : List.IsInfix [x,y] ((ns++[x])++y::ss) := ⟨ns,ss,by simp⟩
      exact False.elim (Rat.not_le.mpr big (small_infix small s).1)
  exact .inr ⟨ds,post,by rw [← d,← b]⟩

def Isolated (I : Instance V) (a : V) (R : Rat) (us vs : List V) :=
  ∀ ws, List.IsInfix ws us → Strip.Small I a R ws →
    ∀ z ∈ ws, z ∈ vs → List.IsInfix ws vs

omit [DecidableEq V] in
theorem Isolated.both (h : Isolated I a R us ((xs++[x])++y::ys))
    (nd : ((xs++[x])++y::ys).Nodup) (big : 6*R < I.d a y - I.d a x) :
    Isolated I a R us (xs++[x]) ∧ Isolated I a R us (y::ys) := by
  have dis := (List.nodup_append.mp nd).2.2
  constructor
  · intro ws k sm z m n
    have sub := h ws k sm z m (List.mem_append.mpr (.inl n))
    exact (no_cross big sub sm).resolve_right (fun i => dis z n z (i.subset m) rfl)
  intro ws k sm z m n
  have sub := h ws k sm z m (List.mem_append.mpr (.inr n))
  exact (no_cross big sub sm).resolve_left (fun i => dis z (i.subset m) z n rfl)

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
