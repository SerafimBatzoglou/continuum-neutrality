import PaperII.HighPathEncoding

/-!
# Every named tree on the small cube receives a certificate
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {D : Type} {θ ρ κ : K}

open Neutral.Jobs (TreeBits)

def build (i : Stage θ) (O : Preorder (Weak.P i)) (o : @Weak.FitsOrder _ O (Weak.cap i))
    (v : TreeBits Level → @Value _ O) : @Procedure _ O (Weak.cap i) (Age i) := by
  let _ := O
  let _ : Nonempty (Weak.P i) := ⟨Plan.blank _ _⟩
  exact (step (Weak.enough i).1 o (age_small i) (decoded v) level_card.le).choose

theorem law (i : Stage θ) (O : Preorder (Weak.P i)) (o : @Weak.FitsOrder _ O (Weak.cap i))
    (v : TreeBits Level → @Value _ O) :
    let _ := O
    let B := build i O o v
    TreeLaw (decoded v) → Performs (Weak.enough i).1 o (decoded v) B := by
  let _ := O
  let _ : Nonempty (Weak.P i) := ⟨Plan.blank _ _⟩
  exact (step (Weak.enough i).1 o (age_small i) (decoded v) level_card.le).choose_spec

def scheme (θ : K) : Scheme θ :=
  fun i O o x => match x with
  | ⟨.wide,v⟩ => build i O o v
  | ⟨.zero,v⟩ => initial θ i O o ⟨.zero,v⟩
  | ⟨.compact,v⟩ => initial θ i O o ⟨.compact,v⟩

abbrev play (θ : K) := Forest.program (scheme θ)

theorem scheduled (i : Stage θ) (O : Preorder (Weak.P i))
    (o : @Weak.FitsOrder _ O (Weak.cap i)) (x : @Weak.Input _ O)
    (u : @Traces _ (play θ).run.last) :
    let _ := (play θ).run.last
    let _ := O
    let B := play θ i O o x
    let _ := B.action.order
    ∀ T : Input (Cond (Weak.Poset θ) Level), TreeLaw T →
    ∀ π : Projection (Weak.Poset θ) (Weak.P i × B.alphabet),
      (∀ p, (π.proj p).1 = p.cut i) →
      (⟨.wide,encoded u T⟩ : Weak.Input _) = Scheme.pull π (Scheme.pull B.action.projection x) →
      backed u T := by
  let _ := (play θ).run.last
  let _ := O
  obtain ⟨k,v⟩ := x
  cases k with
  | wide =>
    let B := build i O o v
    let _ := B.action.order
    intro _ _ _ _ T d π k e
    let σ : Projection (Weak.Poset θ) (Weak.P i) := {
      proj r := (π.proj r).1
      mono _ _ l := B.action.base (π.mono l)
      lift r w l := by
        obtain ⟨t,b,a⟩ := π.lift r (w,(π.proj r).2) (B.action.same l _)
        exact ⟨t,b,B.action.base a⟩ }
    have surj : Function.Surjective σ.proj :=
      fun p => ⟨p.send,(k p.send).trans p.restore⟩
    have eq : encoded u T = fun j => BooleanTest.pull σ (v j) :=
      eq_of_heq (Sigma.mk.inj e).2
    have a := of_proper o.proper
    have t := of_proper (B.fits (Weak.enough i).1 o).proper
    rw [recovered a u σ surj v T eq] at d ⊢
    rw [Bridge.plain_comp a t u B.action.projection π σ (fun _ => rfl)]
    exact (Bridge.plain π Level).transfers t u ((law i O o v)
      (((Bridge.plain σ Level).tree a u surj _).mp d))
  | compact | zero =>
    intro _ _ _ _ T d π k e
    cases (Sigma.mk.inj e).1

theorem all (h : θ.IsInaccessible) (u : @Traces _ (play θ).run.last) :
    let _ := (play θ).run.last
    ∀ T : Input (Cond (Weak.Poset θ) Level), TreeLaw T → backed u T := by
  let _ := (play θ).run.last
  intro _ T v
  obtain ⟨i,o,π,k,e⟩ := (play θ).scheduled h ⟨.wide,encoded u T⟩
  exact scheduled i _ o _ u T v π k e

theorem extension (h : θ.IsInaccessible) (X : Type) :
    let _ := (play θ).run.last
    let P := Weak.Poset θ
    let t := of_proper ((play θ).prepared h).2.1
    (∀ T : Input (Cond P X), ∃ U : Input (Cond P Level), ∃ π : Projection P P,
      Function.Surjective π.proj ∧ ∃ b : Bridge π Level X, b.table t U = T) →
    Neutral.WeakTree.Certified (Cond P X) := by
  let _ := (play θ).run.last
  have t := of_proper ((play θ).prepared h).2.1
  intro _ _ _ k T v
  obtain ⟨U,π,s,b,rfl⟩ := k T
  exact solved (b.transfers t t (all h t U ((b.tree t t s U).mp v)))

theorem small_certified (h : θ.IsInaccessible) :
    let _ := (play θ).run.last
    Neutral.WeakTree.Certified (Cond (Weak.Poset θ) Level) := by
  let _ := (play θ).run.last
  have t := of_proper ((play θ).prepared h).2.1
  exact fun T v => solved (all h t T v)

end Rain

end
end PaperII.HighPath
