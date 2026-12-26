import PaperII.HighPathTickets

/-!
# Transport of finite error budgets to larger named algebras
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

variable {L D E : Sheet} {B : Family P Sheet}

def backed (t : Traces P) (T : Input (Cond P Y)) := ∃ W, promise t T W

namespace Bridge
variable (b : Bridge π Y Z) (t : Traces P) (u : Traces R)

theorem at_charge (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (v w : Chip) (r : R) : ∀ᶠ G in generic r,
    charged u (b.table t T) (b.copy t W) v w G =
    (b.act G).send (charged t T W v w (push π G)) := by
  have same (x y : Node) : ∀ᶠ G in generic r, val u
      (bond (b.table t T) (b.copy t W) x y) G = (b.act G).send
        (val t (bond T W x y) (push π G)) := by
    rw [b.copied t u]
    exact (depicts u _).eq u (b.depicts_send t u _) r
  filter_upwards [same w.1 v.1,same v.1 w.1] with G i j
  unfold charged
  split
  · have sup (x y : Neutral.Random.Event Y) :
        (b.act G).send (x ⊔ y) = (b.act G).send x ⊔ (b.act G).send y := by
      simpa only [compl_inf,compl_compl] using
        (show (b.act G).send (xᶜ ⊓ yᶜ)ᶜ = ((b.act G).send x) ⊔ (b.act G).send y from by
          rw [(b.act G).compl,(b.act G).inf,(b.act G).compl,(b.act G).compl,
            compl_inf,compl_compl,compl_compl])
    rw [i,j,sup]
  exact (b.act G).bottom.symm

theorem sound {r : R} (s : Sound t T W (π.proj r) D) :
    Sound u (b.table t T) (b.copy t W) r D := by
  have e (v : D) := eventually_countable_forall.mpr
    (fun w : D => b.at_charge t u T W v.val w.val r)
  refine ⟨s.1,?_⟩
  filter_upwards [(HighRandom.projection π r).eventually s.2,
    eventually_countable_forall.mpr e] with G c d
  intro v i
  have y : load u (b.table t T) (b.copy t W) D v G =
      (b.act G).send (load t T W D v (push π G)) := by
    unfold load
    rw [(b.act G).sups]
    exact iSup_congr (fun w => d ⟨v,i⟩ w)
  rw [y,volume]
  exact c _ i

def forward (π : Projection R P) (a : ArrayOf P) : ArrayOf R :=
  fun x n => {
    val k := BooleanTest.pull π ((a x n).val k)
    single p i j := (a x n).single _ _ _
    total p := by
      obtain ⟨q,g,k,y⟩ := (a x n).total (π.proj p)
      obtain ⟨r,l,w⟩ := π.lift p q g
      exact ⟨r,l,k,Value.down ((a x n).val k) w y⟩ }

theorem transfers (h : backed t T) : backed u (b.table t T) := by
  obtain ⟨W,e,a,k⟩ := h
  exact ⟨b.copy t W,b.entries t u e,forward π a,fun p _ i => b.sound t u (k (π.proj p) _ i)⟩

theorem comp (π : Projection R P) (σ : Projection S R) (ρ : Projection S P)
    (m : ∀ s, ρ.proj s = π.proj (σ.proj s)) (G : Point S) :
    push ρ G = push π (push σ G) := by
  ext p
  constructor
  · rintro ⟨s,l,i⟩
    exact ⟨_,⟨s,l,le_rfl⟩,by rwa [← m]⟩
  rintro ⟨r,⟨s,l,j⟩,k⟩
  exact ⟨s,l,by rw [m]; exact (π.mono j).trans k⟩

include u in
theorem plain_comp (v : Traces S) (π : Projection R P) (σ : Projection S R) (ρ : Projection S P)
    (m : ∀ s, ρ.proj s = π.proj (σ.proj s)) (T : Input (Cond P Y)) :
    (plain ρ Y).table t T = (plain σ Y).table u ((plain π Y).table t T) := by
  funext i
  refine (link (plain σ Y) u v ((plain π Y).depicts_send t u (T i))
    ((plain ρ Y).depicts_send t v _) ?_).symm
  intro G
  rw [comp π σ ρ m]
  rfl

end Bridge

theorem after (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (e : Entries T W) (u : @Traces _ (action t T W).order) :
    let A := action t T W
    let _ := A.order
    backed u ((Bridge.plain A.projection Y).table t T) := by
  let A := action t T W
  let _ := A.order
  let b := Bridge.plain A.projection Y
  exact ⟨b.copy t W,b.entries t u e,bids t T W,
    fun p D i => b.sound t u (bids_valid t T W p D i)⟩

end Rain

end
end PaperII.HighPath
