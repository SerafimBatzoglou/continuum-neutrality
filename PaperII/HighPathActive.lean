import PaperII.HighPathGuard

/-!
# Internal finite game strategy at a master prefix

The guide has a common upper bound on its first endpoints. For a
given table in the countable hull and any sufficiently large starting
ordinal, prefix genericity gives a compatible winning cone represented
in that hull. All finite replies used on this cone stay in the hull.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

theorem guides (K : Cuts a b c) (F : Field P c.ToType)
    (s : #P < Order.cof a.ToType) : Nonempty (guideAt K F) := by
  apply guide _ K.sizes
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact mul_lt_of_lt (aleph0_lt_aleph_one.trans K.sizes.a).le s
    (Branches.level_card.trans_lt K.sizes.a)

theorem represented (K : Cuts a b c) (l : Cuts.Moves a b c) :
    Often fun M => (K.dom M).Has l :=
  (Often.include_set (K.coords_fin l).countable).mono fun _ t => K.coords_iff.mp t

theorem every_move {R : Cuts.Moves a b c → Set c.ToType → Prop}
    (K : Cuts a b c) (h : ∀ l, Often (R l)) :
    Often fun M => ∀ l, (K.dom M).Has l → R l M := by
  apply Often.finite (fun M => {l | (K.dom M).Has l}) (fun _ s => K.has_count s) _ h
  exact fun _ l k => ⟨_,K.coords_iff.mpr k,K.coords_fin l,K.coords_iff.mp Subset.rfl⟩

theorem every_state {R : Cuts.State a b c → Set c.ToType → Prop}
    (K : Cuts a b c) (h : ∀ l, Often (R l)) :
    Often fun M => ∀ l, (K.dom M).Built l → R l M := by
  apply Often.finite (fun M => {l | (K.dom M).Built l}) (fun _ s => K.built_count s) _ h
  intro M s k
  obtain ⟨G,t,l,v⟩ := K.support k
  exact ⟨G,l,t,v _ Subset.rfl⟩

theorem inside (S : guideAt K F) (r : P × I) :
    Often fun M => InternalGuide S r (K.dom M) := by
  have a := (represented K S.origin).and (represented K S.first)
  have b := Often.count fun n => every_state K fun s => every_move K fun l =>
    (represented K (S.point r n s l)).and (represented K (S.endpoint r n s l))
  have d := Often.count fun n => every_state K fun s =>
    visit (up_mono K.a_le).injective fun x =>
      visit (up_mono (le_refl c)).injective fun y =>
        Often.include_one (up (le_refl c) (S.boundB r n s x y))
  refine (a.and (b.and d)).mono ?_
  rintro M ⟨⟨u,v⟩,f,g⟩
  exact ⟨u,v,fun k l => f _ _ k _ l,fun k l m => g _ _ k _ l _ m⟩

def won (K : Cuts a b c) (F : Field P c.ToType) (p : P) (ν : I) :=
  ∀ n, Good (safe K F p ν) initial n

structure Active (S : guideAt K F) (p : P) (M : Set c.ToType) : Prop where
  closed : F.closes p M
  first : (K.dom M).Has S.first
  ready : ∀ i ∈ (K.dom M).mu, ∀ t ≤ p,
    ∃ r ≤ t, ∃ q, r ≤ q ∧ ∃ ν ∈ (K.dom M).mu, i < ν ∧ won K F q ν ∧
      InternalGuide S (q,ν) (K.dom M)

theorem closes {E : Type} {cp : P → E} {ds : Set P → E} {pt : c.ToType → E}
    (ic : Function.Injective cp) (ip : Function.Injective pt) (F : Field P c.ToType) :
    Often fun m => ∀ p, Generic (inferInstance : Preorder P) (cp ⁻¹' m) (ds ⁻¹' m) p →
      F.closes p (pt ⁻¹' m) := by
  let D (t) := {r | (F.see t r).Countable}
  have step (t) : Often fun m => ds (D t) ∈ m ∧
      ∀ r, cp r ∈ m → r ∈ D t → F.see t r ⊆ pt ⁻¹' m := by
    apply (Often.include_one _).and
    apply visit ic
    intro r
    by_cases h : r ∈ D t
    · exact (Often.include_set ((show (F.see t r).Countable from h).image pt)).mono
        fun _ g _ => image_subset_iff.mp g
    exact Often.all fun _ _ e => (h e).elim
  refine (Field.finite_visit ip step).mono ?_
  intro m h p g t j x z
  obtain ⟨r,v,w⟩ := F.live t p x z
  obtain ⟨o,u⟩ := h t j
  obtain ⟨s,y,f,i,e,c⟩ := g _ o (fun a => by
    obtain ⟨b,d,h⟩ := F.small t a
    exact ⟨b,h,d⟩) r v
  exact u s y f (F.down t s i c (w _ e))

theorem active {E : Type} {cp : P → E} {ds : Set P → E} {pt : c.ToType → E}
    (ic : Function.Injective cp) (ip : Function.Injective pt) (S : guideAt K F)
    (proper : PhiTree.Proper P) (s : #P < Order.cof a.ToType) :
    Often fun m => ∀ p, Generic (inferInstance : Preorder P) (cp ⁻¹' m) (ds ⁻¹' m) p →
      Active S p (pt ⁻¹' m) := by
  let D (i : I) := {t | ∃ ν > i, won K F t ν}
  have ui := ip.comp (up_mono K.mu.le).injective
  have z := visit ui fun i => Often.include_one (ds (D i))
  have b := visit ui fun i => visit ic fun q =>
    select (pt ∘ up K.mu.le) (fun ν => ν > i ∧ won K F q ν)
  have e := visit ic fun q => visit ui fun ν => pull_rule ip (inside S (q,ν))
  have a := (closes (ds := ds) ic ip F).and (pull_rule ip (represented K S.first))
  refine (a.and (z.and (b.and e))).mono ?_
  rintro m ⟨⟨f,w⟩,u,l,h⟩ p g
  refine ⟨f _ g,w,?_⟩
  intro i k t j
  obtain ⟨q,qm,o,r,v,x⟩ := g _ (u _ k) (fun y => by
    obtain ⟨q,d,y⟩ := strategy_dense K F proper s y i
    exact ⟨q,y,d⟩) t j
  obtain ⟨ν,n,d,a⟩ := l i k q qm o
  exact ⟨r,v,q,x,ν,n,d,a,h _ qm _ n⟩

theorem Active.guard [Nonempty ι] {S : guideAt K F} {D : ι → LadderTable}
    (h : Active S p Y) (y : Shape Y) (ne : (K.dom Y).mu.Nonempty)
    (d : Family D a b Y) (u : ℕ → Bool) :
    ∀ t ≤ p, ∃ r ≤ t, ∃ g : Finset c.ToType, ↑g ⊆ Y ∧
      ∀ Z, InitialMu Z → ↑g ⊆ Z → Z ⊆ F.see g r → ∀ i, Pass (D i) a b K.mu Z Y u := by
  intro t l
  let w := d.control K y.initial
  let H := w.grid
  obtain ⟨x,k⟩ := ne
  obtain ⟨i,m,_,o⟩ := H.mu.high k fun j =>
    max (H.a.h j S.first.1) (max (H.b.h j S.first.2.1) (H.c.h j S.first.2.2))
  obtain ⟨r,v,q,j,ν,n,d',a,b⟩ := h.ready _ m t l
  have cut : Tall S ν w := by
    intro z
    have w := (o z).trans_le (H.mu.mono z m n d'.le)
    simpa only [max_lt_iff] using w
  have c : F.closes r Y := fun s g => (F.down s p r (v.trans l)).trans (h.closed s g)
  exact ⟨r,v,NamedGame.guard d y c j b n a cut u⟩

end NamedGame

end
end PaperII.HighPath
