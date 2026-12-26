import PaperII.HighPathRelative

/-!
# Uniform finite games above a small prefix

The obstruction at each position can be dominated simultaneously
for all prefix conditions, since there are fewer conditions than
the cofinalities of the three cuts. The resulting countable list of
stable families is chosen before any further strengthening.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame

variable {A B C P : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]

structure Room (P A B C : Type) [LinearOrder A] [LinearOrder B] [LinearOrder C] : Prop where
  sizes : Sizes A B C
  small : #P < Order.cof A

variable (k : Room P A B C)
    (wins : P → I → Position A B C → Prop)
    (weak : ∀ r ν s t, Weaker s t → wins r ν t → wins r ν s)

include k weak in
theorem dominate_all (s : Position A B C) (n : ℕ) :
    ∃ l : Triple A B C, ∀ r ν p e, l ≤ p → Below p e →
      Good (wins r ν) (play s l p e) n → Good (wins r ν) s (n+1) := by
  choose f hf using fun r => dominate k.sizes (wins r) (weak r) s n
  have b : #P < Order.cof B := k.small.trans_le ((cof_bound _).trans k.sizes.b.le)
  have c : #P < Order.cof C := b.trans_le ((cof_bound _).trans k.sizes.c.le)
  obtain ⟨x,hx⟩ := strict_bound k.small fun r => (f r).1
  obtain ⟨y,hy⟩ := strict_bound b fun r => (f r).2.1
  obtain ⟨z,hz⟩ := strict_bound c fun r => (f r).2.2
  refine ⟨(x,y,z),?_⟩
  intro r ν p e l d g
  have j : f r ≤ (x,y,z) := ⟨(hx r).le,(hy r).le,(hz r).le⟩
  have w : Weaker s s := ⟨⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩⟩
  exact hf r ν p e (j.trans l) d (g.weaken (weak r ν) (w.play j _ _))

variable [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C]

include k weak in
theorem finite (n : ℕ) :
    ∃ F, ∀ H : I → Position A B C, Stable H → Ready H F →
      ∃ L : I → Position A B C, Stable L ∧
        ∀ r ν, wins r ν (L ν) → Good (wins r ν) (H ν) n := by
  induction n with
  | zero =>
    choose F _ using fun s => dominate_all k wins weak s 0
    exact ⟨F,fun H h _ => ⟨H,h,fun _ _ g => g⟩⟩
  | succ n ih =>
    obtain ⟨G,hG⟩ := ih
    choose F hF using fun s => dominate_all k wins weak s n
    refine ⟨F,?_⟩
    intro H h r
    obtain ⟨p,e,hpe,s,w⟩ := advance k.sizes G h r
    obtain ⟨L,u,o⟩ := hG _ s w
    exact ⟨L,u,fun t ν g => hF _ t ν p (e ν) (hpe ν).1 (hpe ν).2 (o t ν g)⟩

include k weak in
theorem catalogue :
    ∃ L : ℕ → I → Position A B C, (∀ n, Stable (L n)) ∧
      ∀ r ν, (∀ n, wins r ν (L n ν)) → ∀ n, Good (wins r ν) initial n := by
  have one (n) : ∃ L : I → Position A B C, Stable L ∧
      ∀ r ν, wins r ν (L ν) → Good (wins r ν) initial n := by
    obtain ⟨F,hF⟩ := finite k wins weak n
    have supported (D : Type) : Supported (fun _ => (Track.empty : Track D)) :=
      ⟨⟨∅,finite_empty,fun _ => rfl⟩,fun _ _ => ClubFor.all fun _ _ _ h => by cases h⟩
    have prepared {D : Type} [LinearOrder D] (l : D) :
        Prepared (fun _ => (Track.empty : Track D)) (fun _ => l) :=
      ⟨l,fun _ => le_rfl,fun _ _ => ClubFor.all fun _ _ _ _ h => by cases h⟩
    exact hF (fun _ => initial) ⟨supported A,supported B,supported C⟩
      ⟨prepared (F initial).1,prepared (F initial).2.1,prepared (F initial).2.2⟩
  choose L h u using one
  exact ⟨L,h,fun r ν b n => u n r ν (b n)⟩

end NamedGame

theorem proper_hulls {P X : Type} [Preorder P] {f : P → X} {d : Set P → X}
    (i : Function.Injective f) (j : Function.Injective d) (h : PhiTree.Proper P) :
    Often fun m : Set X => ∀ p, f p ∈ m →
      ∃ q ≤ p, Generic (inferInstance : Preorder P) (f ⁻¹' m) (d ⁻¹' m) q := by
  obtain ⟨Y,g,e,k,a,c,w⟩ := h
  let l : X → X ⊕ Y := Sum.inl
  let u : Y → X ⊕ Y := Sum.inr
  apply descend (show Function.Injective l from fun _ _ => Sum.inl.inj)
  have ui : Function.Injective u := fun _ _ => Sum.inr.inj
  have li : Function.Injective l := fun _ _ => Sum.inl.inj
  have r : Often fun s : Set (X ⊕ Y) =>
      ∀ b : Finset Y, (↑b : Set Y) ⊆ u ⁻¹' s → k b ⊆ u ⁻¹' s := by
    let rule : Moore.Iteration.Skolem.Rule Y := fun t => ⟨k t.toFinset,c _⟩
    have cl : Often (Moore.Iteration.Skolem.Closed rule) := ⟨rule,fun _ _ t => t⟩
    refine (pull_rule ui cl).mono ?_
    intro s o b sub
    have t := o b.toList (fun _ v => sub (Finset.mem_toList.mp v))
    simpa [rule] using t
  have z := visit (li.comp i) fun p => Often.include_one (u (g p))
  have b := visit (ui.comp a) fun p => Often.include_one (l (f p))
  have v := visit (li.comp j) fun D => Often.include_one (u (e D))
  have cnt := Often.all (P := fun m : Set (X ⊕ Y) => m.Countable) fun _ y => y
  refine (cnt.and (r.and (z.and (b.and v)))).mono ?_
  rintro m ⟨sm,cl,x,y,t⟩ p o
  obtain ⟨q,qp,b⟩ := w (u ⁻¹' m) (sm.preimage ui) cl p (x p o)
  refine ⟨q,qp,?_⟩
  intro D n den r l
  obtain ⟨s,k,h,v'⟩ := b D (t D n) (fun x => by
    obtain ⟨z,h,j⟩ := den x
    exact ⟨z,j,h⟩) r l
  exact ⟨s,y _ h,k,v'⟩

theorem realize {X : Type} {A : Set X → Prop} (h : Often A) : ∃ s, A s := by
  obtain ⟨k,f⟩ := h
  exact ⟨_,f _ (Moore.Iteration.Skolem.countable k countable_empty)
    (Moore.Iteration.Skolem.closed_hull k ∅)⟩

end
end PaperII.HighPath
