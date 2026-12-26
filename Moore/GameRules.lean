import Moore.Along
import Moore.MasterChoice
import Moore.GameClosure

/-!
# Closing the main hull for the forced game

The point and endpoint choices need not be ground functions of the
requests. Each requested response is reflected by a dense family. The
main hull is closed under countably many parameters per finite support.
-/
namespace Moore.Iteration.Skolem
open Set Moore.Traces Moore.Game Moore.Reading Ordinal
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U] [Nonempty U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i}
  {G : Geometry F} {C : AntichainChoice U}
  {a b c : Game.O} (K : Cuts a b c)
  {X : Type*}

def points (c : Game.O) (S : Set (Tag A L U)) (F : Language A L W B) :=
  (mark F U (k := c)) ⁻¹' S

omit [Preorder U] [Nonempty U] in
theorem points_count {S : Set (Tag A L U)} (cnt : S.Countable) :
    (points c S F).Countable := cnt.preimage (mark_inj _ _ _)

omit [Preorder U] [Nonempty U] in
theorem Often.points_in {s : Set c.ToType} (cnt : s.Countable) :
    Often fun S : Set (Tag A L U) => s ⊆ points c S F :=
  (include_set (cnt.image (mark F U))).mono fun _ h => image_subset_iff.mp h

omit [Preorder U] [Nonempty U] in
theorem Often.pointwise {t : Game.O} (le : t ≤ c) {P : t.ToType → Set (Tag A L U) → Prop}
    (h : ∀ x, Often (P x)) :
    Often fun S => ∀ x ∈ up le ⁻¹' points c S F, P x S := by
  apply finite (fun S => up le ⁻¹' points c S F)
    (fun _ cnt => (points_count cnt).preimage (up_mono le).injective) _ h
  exact fun _ x hx => ⟨{mark F U (up le x)},singleton_subset_iff.mpr hx,finite_singleton _,rfl⟩

omit [Preorder U] [Nonempty U] in
theorem Often.built {P : Forced.State a b c → Set (Tag A L U) → Prop}
    (h : ∀ s, Often (P s)) :
    Often fun S => ∀ s, (K.dom (points c S F)).Built s → P s S := by
  apply finite (fun S => {s | (K.dom (points c S F)).Built s})
    (fun _ cnt => K.built_count (points_count cnt)) _ h
  intro S s hs
  obtain ⟨t,fin,sub,u⟩ := K.support (Y := points c S F) hs
  refine ⟨mark F U '' t,image_subset_iff.mpr sub,fin.image _,u _ ?_⟩
  exact fun _ m => mem_image_of_mem _ m

omit [Preorder U] [Nonempty U] in
theorem Often.has {P : Forced.Points a b c → Set (Tag A L U) → Prop}
    (h : ∀ l, Often (P l)) :
    Often fun S => ∀ l, (K.dom (points c S F)).Has l → P l S := by
  apply finite (fun S => {l | (K.dom (points c S F)).Has l})
    (fun _ cnt => K.has_count (points_count cnt)) _ h
  intro S l hl
  refine ⟨mark F U '' K.coords l,image_subset_iff.mpr (K.coords_iff.mpr hl),
    (K.coords_fin _).image _,K.coords_iff.mp ?_⟩
  exact fun _ m => mem_image_of_mem _ m

open Forced (win Along)
variable (G : Geometry F) (C : AntichainChoice U)
    (P : I → Forced.State a b c → Cond F R → Prop)
    (Bds : Forced.Limits a.ToType b.ToType c.ToType)

def live (D : Set (Cond F R)) (ν : I) (n : ℕ) (s : Forced.State a b c) :=
  ∃ p ∈ D, win (P ν) s n p

theorem start_rule
    (down : ∀ ν, Forced.PayDown (P ν))
    (st : ∀ j : I, ∀ p, ∃ q ≤ p, ∃ ν > j, ∀ n, win (P ν) initial n q) :
    Often fun S => ∀ j ∈ (K.dom (points c S F)).mu, ∀ p, InternalAt G C S p →
      ∃ q ≤ p, ∃ ν ∈ (K.dom (points c S F)).mu, j < ν ∧ ∀ n, win (P ν) initial n q := by
  apply Often.pointwise K.mu.le
  intro j
  apply (Often.witness G C (R := R) (fun _ => True)
    (fun q ν => j < ν ∧ ∀ n, win (P ν) initial n q) (fun _ _ _ _ => trivial)
    (fun _ _ le _ z => ⟨z.1,fun n => Forced.down (down _) (z.2 n) le⟩)
    (fun p _ => st j p)
    (fun ν => ⟨{mark F U (up K.mu.le ν)},countable_singleton _⟩)).mono
  intro S h p m
  obtain ⟨q,l,ν,t,r⟩ := h p m trivial
  exact ⟨q,l,ν,t (mem_singleton _),r⟩

theorem step_rule
    (down : ∀ ν, Forced.PayDown (P ν)) (resp : Forced.Bounded P Bds) :
    Often fun S => ∀ ν ∈ (K.dom (points c S F)).mu, ∀ n : ℕ, ∀ s,
      (K.dom (points c S F)).Built s → ∀ l, (K.dom (points c S F)).Has l →
      (K.dom (points c S F)).Has (Bds.bound s l) ∧
        ∀ p, InternalAt G C S p → win (P ν) s (n+1) p →
          ∃ q ≤ p, ∃ x e, (K.dom (points c S F)).Has x ∧ (K.dom (points c S F)).Has e ∧
            Forced.Respond P Bds ν n s l x e q := by
  apply Often.pointwise K.mu.le
  intro ν
  apply Often.count
  intro n
  apply Often.built K
  intro s
  apply Often.has K
  intro l
  let outs (t : Forced.Points a b c × Forced.Points a b c) : Outputs (Tag A L U) :=
    ⟨mark F U '' (K.coords t.1 ∪ K.coords t.2),
      (((K.coords_fin _).union (K.coords_fin _)).image _).countable⟩
  have h := Often.witness G C (R := R) (win (P ν) s (n+1))
    (fun q (t : Forced.Points a b c × Forced.Points a b c) => Forced.Respond P Bds ν n s l t.1 t.2 q)
    (fun _ _ le w => Forced.down (down _) w le)
    (fun _ _ le _ z => ⟨z.1,z.2.1,z.2.2.1,Forced.down (down _) z.2.2.2 le⟩)
    (by
      intro p w
      obtain ⟨q,le,x,e,r⟩ := resp ν n s l p w
      exact ⟨q,le,(x,e),r⟩) outs
  apply ((Often.points_in (F := F) (K.coords_fin (Bds.bound s l)).countable).and h).mono
  rintro S ⟨h1,h2⟩
  refine ⟨K.coords_iff.mp h1,?_⟩
  intro p m w
  obtain ⟨q,le,⟨x,e⟩,sub,k⟩ := h2 p m w
  have r : K.coords x ∪ K.coords e ⊆ points c S F := image_subset_iff.mp sub
  exact ⟨q,le,x,e,K.coords_iff.mp (subset_union_left.trans r),
    K.coords_iff.mp (subset_union_right.trans r),k⟩

end
end Moore.Iteration.Skolem
