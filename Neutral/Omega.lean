import Neutral.LiftFilter

/-! The common lower-bound clause in ALM Definition 3.2. For the
second model only its countable set of prefix conditions is needed.
Genericity at that model is tested on the dense set deciding row δ. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P} {δ : I}
variable {M : Inside N δ} {G : Set P} {a : Pair N}

def values (N : Input P) (T : Set P) (δ : I) :=
  {y : Row δ | ∃ p ∈ T, N.fixes p y}

theorem count_values (N : Input P) (h : AtLimit δ) {T : Set P} (sm : T.Countable) :
    (values N T δ).Countable := by
  let J := {p ∈ T | ∃ y : Row δ, N.fixes p y}
  have : Countable J := (sm.mono (show J ⊆ T from fun _ m => m.1)).to_subtype
  choose f e using fun j : J => j.property.2
  apply (countable_range f).mono
  rintro y ⟨p,m,k⟩
  exact ⟨⟨p,m,y,k⟩,N.unique h (e _) k⟩

def Master (r : P) (T : Set P) (D : Set P) :=
  ∀ q ≤ r, ∃ p ∈ T, p ∈ D ∧ Compatible q p

def Decides (N : Input P) (δ : I) := {p | ∃ y : Row δ, N.fixes p y}

theorem captured (h : AtLimit δ) {T : Set P} {r q : P}
    (m : Master r T (Decides N δ)) (l : q ≤ r) {y : Row δ} (a : N.fixes q y) :
    y ∈ values N T δ := by
  obtain ⟨p,hp,⟨z,k⟩,v,e,u⟩ := m q l
  have eq := N.unique h (N.down e a) (N.down u k)
  exact ⟨p,hp,eq.symm ▸ k⟩

theorem lower_union {f : Writer} {H : Set (Pair N)} (lift : Lift M G a H)
    (u : UnionOf δ H f) (h : AtLimit δ) {T : Set P}
    (pass : ∀ y ∈ values N T δ, Success y.1 f y.2)
    (r : P) (lb : ∀ p ∈ G, r ≤ p) (m : Master r T (Decides N δ)) :
    Allows N r (part δ f) ∧ ∀ x ∈ H, (r ≤ x.base ∧ part δ f ≤ x.data) := by
  have le (x) (xH : x ∈ H) : r ≤ x.base :=
    lb _ (lift.proj ▸ (mem_image_of_mem Pair.base xH : x.base ∈ Pair.base '' H))
  refine ⟨?_,fun x k => ⟨le x k,u.below x k⟩⟩
  intro i l hi q k y e
  change i ≤ δ at l
  rcases l.eq_or_lt with rfl|lt
  · exact same_tail _ (pass y (captured h m k e))
      ⟨0,fun n _ => read_part _ f (y.1.low n)⟩
  obtain ⟨x,xH,ix⟩ := u.high i lt
  exact same_tail _ (x.yes i ix.le hi q (k.trans (le _ xH)) y e)
    ⟨0,fun n _ => (u.below x xH).2 _ ((y.1.low n).trans ix)⟩

/-- The same H and the same actual fragment work for every tower master
r below G. This conclusion also covers the case of no such master. -/
theorem omega_complete (tot : Total P) (g : Generic M G)
    (blank : part (Check.index 0) (fun _ => piece (fun _ => false) 0) ∈ M.parts)
    (a₀ : a.base ∈ G) (a₁ : a.data ∈ M.parts) (h : AtLimit δ)
    (base : Ladder δ) (T : Set P) (sm : T.Countable) :
    Dense (Decides N δ) ∧
    ∃ H, Lift M G a H ∧ ∃ t : Part, t.top = δ ∧
      ∀ r, (∀ p ∈ G, r ≤ p) → Master r T (Decides N δ) →
        Allows N r t ∧ ∀ x ∈ H, (r ≤ x.base ∧ t ≤ x.data) := by
  have cnt := count_values N h sm
  obtain ⟨D,w,z,sp,k,b,c⟩ := simultaneous base (M.low _ a₁)
    _ (cnt.image Prod.fst) _ (cnt.image Prod.snd)
  have o : Live M G D w a := ⟨a₀,a₁,fun i m l => (l.not_ge (k i m)).elim⟩
  obtain ⟨H,l,f,u,e⟩ := build tot g sp blank o base
  exact ⟨N.decide tot h,H,l,part δ f,rfl,lower_union l u h (T := T)
    (fun _ m => ⟨z,c f e _ (mem_image_of_mem _ m),b _ (mem_image_of_mem _ m)⟩)⟩

end
end Neutral.ListStep.Prefix
