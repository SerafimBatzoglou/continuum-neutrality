import PaperII.HighCubeSelection

/-!
# Moving names between variable random cubes

A single finite panel involves finitely many local decisions. Combine
these before choosing a name for its relabelled panel. The countable
liminf representation then commutes with every coordinate pullback.
-/
namespace PaperII.HighPath.Rain
open Continuum Set Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
open scoped Classical
noncomputable section
variable {P X Y : Type} [Preorder P]

open Neutral.Random (Cut panel)

def idProj (P : Type) [Preorder P] : Projection P P where
  proj := id
  mono := monotone_id
  lift _ s l := ⟨s,l,le_rfl⟩

namespace Cube

theorem push_eq (p : P) : ∀ᶠ G in generic p, push (idProj P) G = G := by
  filter_upwards [base p] with G h
  ext x
  exact ⟨fun ⟨_,m,l⟩ => h.up m l,fun m => ⟨x,m,le_rfl⟩⟩

theorem batch {I : Type} [Fintype I] [Nonempty Y] (A : I → Y → Point P → Prop)
    (k : ∀ i p, ∃ q ≤ p, ∃ a, ∀ᶠ G in generic q, A i a G) (p : P) :
    ∃ q ≤ p, ∃ a : I → Y, ∀ᶠ G in generic q, ∀ i, A i (a i) G := by
  suffices ∀ s : Finset I, ∃ q ≤ p, ∃ a : I → Y, ∀ᶠ G in generic q, ∀ i ∈ s, A i (a i) G by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,fun _ => Classical.arbitrary Y,Eventually.of_forall fun _ _ e =>
      (Finset.notMem_empty _ e).elim⟩
  | @insert i s m ih =>
    obtain ⟨q,l,a,h⟩ := ih
    obtain ⟨r,t,y,e⟩ := k i q
    refine ⟨r,t.trans l,Function.update a i y,?_⟩
    filter_upwards [h.filter_mono (generic_mono t),e] with G u v
    intro j f
    by_cases z : j = i
    · rw [z,Function.update_self]
      exact v
    rw [Function.update_of_ne z]
    exact u j ((Finset.mem_insert.mp f).resolve_left z)

def changePanel (s : Cut X) (f : s.1 → Y) : Cut Y :=
  let D := Finset.univ.image f
  let a : s.1 → D := fun i => ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  ⟨D,{x | x ∘ a ∈ s.2}⟩

theorem mem_change (s : Cut X) (f : s.1 → Y) (x : Y → Bool) :
    x ∈ panel (changePanel s f) ↔ (fun i => x (f i)) ∈ s.2 := Iff.rfl

theorem forwards (s : Cut X) (f : s.1 → Y) (e : X ↪ Y)
    (h : ∀ i, e i.val = f i) : Neutral.Random.Pull.project e ⁻¹' panel s = panel (changePanel s f) := by
  ext x
  rw [mem_change]
  change (fun i : s.1 => x (e i.val)) ∈ s.2 ↔ _
  simp only [h]

theorem backwards (s : Cut Y) (f : s.1 → X) (e : X ↪ Y)
    (h : ∀ i, e (f i) = i.val) : Neutral.Random.Pull.project e ⁻¹' panel (changePanel s f) = panel s := by
  ext x
  rw [mem_preimage,mem_change]
  change (fun i : s.1 => x (e (f i))) ∈ s.2 ↔ _
  simp only [h]
  rfl

def liftCube (e : X ↪ Y) : LiftCube X Y :=
  Neutral.Random.Pull.embedding (Neutral.Random.Pull.preserves e)

theorem transport (e : X ↪ Y) (s : ℕ → Cut X) (t : ℕ → Cut Y)
    (h : ∀ n, Neutral.Random.Pull.project e ⁻¹' panel (s n) = panel (t n)) :
    (liftCube e).send (Neutral.Random.fromCuts s) = Neutral.Random.fromCuts t := by
  apply ((Neutral.Random.Pull.rep (Neutral.Random.Pull.preserves e)
    (Neutral.Random.from_rep s)).eq (Neutral.Random.from_rep t)).mpr
  simp only [preimage_iUnion,preimage_iInter,h]
  exact Eventually.of_forall fun _ => Iff.rfl

variable (j : Point P → Level ↪ X)

theorem relabel [Nonempty X] (l : ∀ i, Located (fun G => j G i))
    (v : Neutral.Long.Mix.Name P (Cut Level)) :
    let _ := cut_nonempty Level
    let _ := cut_nonempty X
    ∃ w : Neutral.Long.Mix.Name P (Cut X), ∀ p, ∀ᶠ G in generic p,
      Neutral.Random.Pull.project (j G) ⁻¹' panel (HighRandom.read v G) = panel (HighRandom.read w G) := by
  intro _ _
  apply choose_name (R := fun t G => Neutral.Random.Pull.project (j G) ⁻¹' panel (HighRandom.read v G) = panel t)
  intro p
  obtain ⟨q,m,s,k⟩ := located_read v p
  obtain ⟨r,u,f,y⟩ := batch (fun (i : s.1) x G => j G i.val = x) (fun i => l i.val) q
  refine ⟨r,u.trans m,changePanel s f,?_⟩
  filter_upwards [k.filter_mono (generic_mono u),y] with G a b
  rw [a]
  exact forwards s f _ b

def bridge [Nonempty X] (l : ∀ i, Located (fun G => j G i)) :
    Bridge (idProj P) Level X where
  act G := liftCube (j G)
  move := by
    intro f h
    obtain ⟨e,m⟩ := h.code
    let _ := cut_nonempty Level
    let _ := cut_nonempty X
    choose w k using fun n => relabel j l (e n)
    apply (track w).congr
    intro p
    filter_upwards [m p,push_eq p,eventually_countable_forall.mpr (fun n => k n p)] with G a b c
    rw [b,← a]
    exact transport (j G) (fun n => HighRandom.read (e n) G)
      (fun n => HighRandom.read (w n) G) c

def witness [Nonempty X] (s : Cut X) (k : ℕ) : X :=
  let x := Classical.arbitrary X
  ((s.1.countable_toSet.insert x).exists_eq_range (insert_nonempty _ _)).choose k

theorem witness_hit [Nonempty X] (s : Cut X) (i : s.1) :
    ∃ k, witness s k = i.val := by
  let x := Classical.arbitrary X
  have a : i.val ∈ insert x (↑s.1 : Set X) := .inr i.property
  rw [((s.1.countable_toSet.insert x).exists_eq_range (insert_nonempty _ _)).choose_spec] at a
  exact a

theorem retrieve [Nonempty X] (v : Neutral.Long.Mix.Name P (Cut X)) :
    let _ := cut_nonempty Level
    let _ := cut_nonempty X
    (∀ k p, ∃ q ≤ p, ∃ a, ∀ᶠ G in generic q, j G a = witness (HighRandom.read v G) k) →
    ∃ w : Neutral.Long.Mix.Name P (Cut Level), ∀ p, ∀ᶠ G in generic p,
      Neutral.Random.Pull.project (j G) ⁻¹' panel (HighRandom.read w G) =
        panel (HighRandom.read v G) := by
  intro _ _ h
  have : Nonempty Level := mk_ne_zero_iff.mp (by rw [level_card]; exact (aleph_pos _).ne')
  apply choose_name (R := fun t G =>
    Neutral.Random.Pull.project (j G) ⁻¹' panel t = panel (HighRandom.read v G))
  intro p
  obtain ⟨q,m,s,k⟩ := located_read v p
  choose u a using witness_hit s
  obtain ⟨r,t,f,y⟩ := batch
    (fun (i : s.1) x G => j G x = witness (HighRandom.read v G) (u i)) (fun i => h (u i)) q
  refine ⟨r,t.trans m,changePanel s f,?_⟩
  filter_upwards [k.filter_mono (generic_mono t),y] with G e z
  rw [e]
  apply backwards
  intro i
  rw [z,e,a]

end Cube
end
end PaperII.HighPath.Rain
