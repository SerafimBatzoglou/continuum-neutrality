import Moore.SealFusion
import Moore.SealGuess

/-!
# A row of the binary construction

Each binary segment has exactly one new level. If the diamond
instruction names distinct segments and a dense family, replace
the default level on those segments by the simultaneous extension.
-/

namespace Moore.PathFamily.Seal
open Branches Set
open scoped Classical
noncomputable section

variable {δ : Level} {G F : Grid} {B : Row} {p q : Path}
    {n : ℕ} {a b : Fin n → Path} {A : Set (Fin n → N)} {e : Code} {D : Set Level}

theorem agree (G : Grid) (h : seg p δ = seg q δ) :
    ∀ i < δ, line G p i = line G q i := by
  intro i hi
  have eq : seg p i = seg q i := seg_eq.mpr fun j hj => seg_eq.mp h j (hj.trans hi)
  exact congrArg (G i) eq

theorem prior_eq {r s : Line} (h : ∀ i < δ, r i = s i) : prior δ r = prior δ s := by
  ext x
  constructor
  · rintro ⟨i,hi,mi⟩
    exact ⟨i,hi,(h i hi).le mi⟩
  rintro ⟨i,hi,mi⟩
  exact ⟨i,hi,(h i hi).ge mi⟩

theorem default_row (h : ∀ p, History δ (line G p)) :
    ∃ B : Row, ∀ p, Top δ (line G p) (B (seg p δ)) := by
  choose t ht using fun p => new_level (h p)
  exact ⟨fun s => t (pad s),fun p => (ht _).congr (agree G (padded p δ))⟩

def Seals (δ : Level) (G : Grid) (B : Row) {n : ℕ} (a : Fin n → Path)
    (A : Set (Fin n → N)) : Prop :=
  Limit δ → Function.Injective (fun j => seg (a j) δ) →
    Dense δ (fun j => line G (a j)) A →
      Covers δ (fun j => line G (a j)) A (fun j => B (seg (a j) δ))

theorem Seals.congr (h : Seals δ G B a A)
    (eq : ∀ j, seg (a j) δ = seg (b j) δ)
    (pr : ∀ j, prior δ (line G (a j)) = prior δ (line F (b j))) :
    Seals δ F B b A := by
  intro l inj d
  have i : Function.Injective (fun j => seg (a j) δ) := by
    simpa only [eq] using inj
  have k : Dense δ (fun j => line G (a j)) A := by
    simpa only [Dense,pr] using d
  simpa only [Covers,pr,eq] using h l i k

theorem seal_row (h : ∀ p, History δ (line G p)) (a : Fin n → Path)
    (A : Set (Fin n → N)) :
    ∃ B : Row, (∀ p, Top δ (line G p) (B (seg p δ))) ∧ Seals δ G B a A := by
  obtain ⟨B,hB⟩ := default_row h
  by_cases l : Limit δ
  · by_cases inj : Function.Injective (fun j => seg (a j) δ)
    · by_cases d : Dense δ (fun j => line G (a j)) A
      · obtain ⟨s,t,c⟩ := simultaneous l (fun j => h (a j)) d
        let key := fun j => seg (a j) δ
        refine ⟨Function.extend key s B,?_,?_⟩
        · intro p
          by_cases m : ∃ j, key j = seg p δ
          · obtain ⟨j,eq⟩ := m
            rw [← eq,inj.extend_apply]
            exact (t j).congr (agree G eq)
          rw [Function.extend_apply' s B _ m]
          exact hB p
        intro _ _ _
        have eq : (fun j => Function.extend key s B (seg (a j) δ)) = s :=
          funext (fun j => inj.extend_apply s B j)
        rw [eq]
        exact c
      exact ⟨B,hB,fun _ _ hd => (d hd).elim⟩
    exact ⟨B,hB,fun _ hi => (inj hi).elim⟩
  exact ⟨B,hB,fun hl => (l hl).elim⟩

structure Rule (e : Code) (D : Set Level) (δ : Level) (G : Grid) (B : Row) : Prop where
  top : ∀ p, Top δ (line G p) (B (seg p δ))
  sealedGuess : Seals δ G B (e.paths D (e.arity D)) (e.family D (e.arity D))

theorem Rule.exists_row (e : Code) (D : Set Level) (h : ∀ p, History δ (line G p)) :
    ∃ B, Rule e D δ G B := by
  obtain ⟨B,t,k⟩ := seal_row h (e.paths D (e.arity D)) (e.family D (e.arity D))
  exact ⟨B,t,k⟩

theorem Rule.congr (h : Rule e D δ G B) (eq : ∀ i < δ, G i = F i) :
    Rule e D δ F B where
  top p := (h.top p).congr fun i hi => congrFun (eq i hi) _
  sealedGuess := h.sealedGuess.congr (fun _ => rfl)
    (fun _ => prior_eq (fun i hi => congrFun (eq i hi) _))

theorem Rule.guessed (h : Rule e D δ G B) (guess : D = e '' payload a A ∩ Iio δ)
    (arity : e (.inl n) < δ) (bits : ∀ (j : Fin n) i, i < δ → e.bit j.val i < δ) :
    Seals δ G B a (e.family D n) := by
  have t := h.sealedGuess
  rw [Code.read_n guess arity] at t
  exact t.congr (Code.read_p guess bits) fun j => prior_eq (agree _ (Code.read_p guess bits j))

end
end Moore.PathFamily.Seal

