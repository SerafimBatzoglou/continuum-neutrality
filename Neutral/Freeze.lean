import Neutral.Resize
/-! Fusion at a fixed regular bound. No short sequence of ground
objects or small subset can be new. -/
namespace Neutral.Adjust
open Moore Continuum Cardinal Set Preparation
open Moore.Iteration (Surjects)
open Value (some_at)
open scoped Classical
noncomputable section
variable {κ ρ θ : K} {X : Type}

variable {P : Type} [Preorder P] {I Y : Type}

def Old (P : Type) [Preorder P] (ρ : K) :=
  ∀ (I : Type), #I < ρ → ∀ Y : Type, ∀ f : I → Y → Value P, ∀ p,
    (∀ i, (⨆ y, f i y).atCond p) →
    ∃ q ≤ p, ∃ g : I → Y, ∀ i, (f i (g i)).atCond q

def Decides (P : Type) [Preorder P] (ρ : K) :=
  ∀ (I : Type), #I < ρ → ∀ f : I → Value P, ∀ p,
    ∃ q ≤ p, ∃ S : Set I, ∀ i, ∀ r ≤ q, (f i).atCond r ↔ i ∈ S

theorem old (h : RegularHeight ρ) (c : ShortClosed ρ P) : Old P ρ := by
  intro I l Y f p t
  obtain ⟨q,k,w⟩ := Batch.together h c l p (fun i r => ∃ y, (f i y).atCond r)
    (fun i => (some_at ..).mp (t i)) (fun _ _ _ b ⟨y,u⟩ => ⟨y,Value.down _ b u⟩)
  choose g a using w
  exact ⟨q,k,g,a⟩

theorem decides (h : RegularHeight ρ) (c : ShortClosed ρ P) : Decides P ρ := by
  intro I l f p
  obtain ⟨q,k,w⟩ := Batch.together h c l p
    (fun i r => (f i).atCond r ∨ (f i).no.atCond r)
    (fun i z _ => (f i).casesAt z)
    (fun _ _ _ b => Or.imp (Value.down _ b) (Value.down _ b))
  refine ⟨q,k,{i | (f i).atCond q},fun i r d => ⟨fun v => ?_,Value.down _ d⟩⟩
  exact (w i).resolve_right fun e => e r d v

theorem kept (s : Old P ρ) (l : κ ≤ ρ) : Preserved P κ := by
  intro α a p f t u v
  have m : #α.ToType < κ := (mk_toType _).trans_lt (lt_ord.mp a)
  obtain ⟨q,d,g,b⟩ := s _ (m.trans_le l) _ f p t
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨r,k,i,z⟩ := (some_at ..).mp (v y) q d
    exact ⟨i,u _ (k.trans d) _ _ _ (Value.down _ k (b i)) z⟩
  exact m.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_surjective onto))

theorem enumerates (l : κ < ρ) (s : Decides P ρ)
    (d : Surjects P (Index ρ) (Set (Index κ))) : Enumerates P κ ρ := by
  obtain ⟨f,e⟩ := d
  let F (j : Index ρ) (i : Index κ) := ⨆ S : {S : Set (Index κ) // i ∈ S}, f j S.val
  refine ⟨F,?_⟩
  intro g p
  obtain ⟨q,k,S,h⟩ := s _ ((mk_ord_toType κ).trans_lt l) g p
  obtain ⟨r,a,j,b⟩ := (some_at ..).mp ((e q).2.2 S) q le_rfl
  refine ⟨r,a.trans k,j,fun i t v => ?_⟩
  rw [h i t (v.trans a)]
  constructor
  · intro m
    obtain ⟨z,w,U,o⟩ := (some_at ..).mp m t le_rfl
    exact (e z).2.1 j _ _ o (Value.down _ (w.trans v) b) ▸ U.property
  intro u
  exact (le_iSup (fun Z : {Z : Set (Index κ) // i ∈ Z} => f j Z.val) ⟨S,u⟩) t (Value.down _ v b)

end
end Neutral.Adjust
