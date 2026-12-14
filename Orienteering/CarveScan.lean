import Orienteering.CarveSparse

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Growth.Cuts

def Near (I : Instance V) (g : Rat) (z : V) (es : List (V × V)) :=
  ∀ e ∈ es, I.d z e.1 ≤ 2*g ∧ I.d z e.2 ≤ 2*g

def Tiny (I : Instance V) (g : Rat) (es : List (V × V)) :=
  ∀ e ∈ es, I.d e.1 e.2 ≤ g

structure Sampled (I : Instance V) (g : Rat) (n : Nat) (x y : V)
    (es : List (V × V)) (ts : List (Trip V)) : Prop where
  path : Trail x y (ts.map edge)
  exactPath : ts.flatMap Trip.arcs = es
  small : ∀ t ∈ ts, Short I g n t

theorem Tiny.rev (d : Tiny I g es) : Tiny I g (backwards es) := by
  intro e m
  obtain ⟨⟨a,b⟩,ma,rfl⟩ := List.mem_map.mp m
  have h := d _ (List.mem_reverse.mp ma)
  change I.d b a ≤ g
  rw [I.symm]
  exact h

/-- The current unfinished step has traversed ds from z to x.
The next arc is at most g, so even the first vertex outside the
sampling ball is within 2g of z. -/
theorem scan (gp : 0 ≤ g) (p : Trail x y es) (tiny : Tiny I g es)
    (prev : Trail z x ds) (near : Near I g z ds) (here : I.d z x ≤ g)
    (len : ds.length + es.length ≤ n) :
    ∃ ts : List (Trip V), ts.length = (nextSamples I g z (es.map Prod.snd)).length+1 ∧
      Sampled I g n z y (ds++es) ts := by
  induction p generalizing z ds with
  | nil x =>
    rw [List.length_nil,Nat.add_zero] at len
    refine ⟨[⟨z,x,ds⟩],rfl,.cons (.nil _),rfl,?_⟩
    intro t m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨show I.d z x ≤ 2*g by grind,prev,len,near⟩
  | @cons v x y es p ih =>
    have next : I.d x v ≤ g := tiny _ (.head _)
    have later : Tiny I g es := fun _ m => tiny _ (.tail _ m)
    have close : I.d z v ≤ 2*g := by have := I.triangle z x v; grind
    have old := prev.append (Trail.cons (x := x) (.nil v))
    have room : Near I g z (ds++[(x,v)]) := by
      intro e m
      rcases List.mem_append.mp m with left|right
      · exact near _ left
      obtain rfl := List.mem_singleton.mp right
      exact ⟨show I.d z x ≤ 2*g by grind,close⟩
    rw [List.length_cons] at len
    rw [List.map_cons,nextSamples]
    split
    · rename_i within
      obtain ⟨ts,lt,h⟩ := ih later old room within
        (by rw [List.length_append,List.length_singleton]; omega)
      rw [List.append_assoc,List.singleton_append] at h
      exact ⟨_,lt,h⟩
    obtain ⟨ts,lt,h⟩ := ih later (.nil v) (by simp [Near]) (by rw [I.diag]; exact gp)
      (by rw [List.length_nil]; omega)
    refine ⟨⟨z,v,ds++[(x,v)]⟩::ts,by rw [List.length_cons,List.length_cons,lt],
      .cons h.path,?_,?_⟩
    · rw [List.flatMap_cons,h.exactPath]
      simp
    intro t m
    rcases List.mem_cons.mp m with eq|mt
    · subst t
      exact ⟨close,old,by dsimp only; rw [List.length_append,List.length_singleton]; omega,room⟩
    exact h.small _ mt

theorem sample_piece (gp : 0 ≤ g) (p : Trail x y es) (tiny : Tiny I g es)
    (var : Sparse I g K (chain x es)) (len : es.length ≤ n) :
    ∃ ts : List (Trip V), ts.length ≤ K ∧ Sampled I g n x y es ts := by
  obtain ⟨ts,eq,ok⟩ := scan gp p tiny (.nil x) (by simp [Near]) (by rw [I.diag]; exact gp)
    (n := n) (by simpa)
  exact ⟨ts,by rw [eq]; exact sampled var,ok⟩

end Orienteering.Discount.Carve
