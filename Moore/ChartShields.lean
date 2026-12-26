import Moore.ChartGuards
import Moore.GameAlong

/-!
# Uniform guards for the sparse answer sets

The finite coordinate set B is fixed before the family of sparse
maps. For a safe family choose t by the simultaneous game, and make
one shield for the union of the regions below p. Restriction to
the region of any stronger condition keeps the same shield.
-/
namespace Moore.Iteration.Chart
open Traces Ordinal Reading Set Successor
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
    {X Z J : Type} [PartialOrder X] [OrderBot X]
    {F : Language A L (Set (Plan A L)) B} {i : O}
    {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
    (V : Chart F i P) {R : Presentation F i} {G : Set (Cond _ R)}
    {d : Stage.Step X Z J} {m : X} {E : J → LadderTable}

theorem shields (K₀ : Game.Cuts a b c)
    (read : ∀ y ∈ d.nodes, y ≠ ⊥ → ∀ t ∈ d.tests y, ∀ x, x ≠ ⊥ → x < y →
      (F.read (Order.succ i) (Cond.plan '' G) (V.label t.1) (V.node y) (V.node x) ↔
        Pass (E t.1) a b hc (P.node x) (P.node y) (P.target y)))
    (pair : ∀ j x y, x ≠ ⊥ → x < y → PairOK (E j) a b (P.node x) (P.node y))
    (lad : ∀ x, x ≠ ⊥ → Game.Cuts.Ladders a b (P.node x) E)
    (h : Successor.Master (V.frame (Cond.plan '' G)) d m) :
    ∃ B : Finset Z, ↑B ⊆ P.body m ∧ (∀ x ∈ d.nodes, x < m → ↑(d.dec x) ⊆ (↑B : Set Z)) ∧
      ∀ H : Finset c.ToType → Skolem.Sparse R c.ToType, Skolem.Safe K₀ H (P.node m) G →
        ∃ p ∈ G, ∃ t : Finset c.ToType, ↑t ⊆ P.node m ∧ ∃ g : X → Finset Z,
          (∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ (↑B : Set Z) ∪ P.stamp '' (↑t : Set c.ToType)) ∧
          ∀ r ≤ p, Shields (V.frame (Cond.plan '' G)) d m
            (fun y => P.node y ⊆ (H t).output r) g := by
  obtain ⟨B,sub,dec,op⟩ := V.guard_basis read pair lad h
  refine ⟨B,sub,dec,?_⟩
  intro H safe
  let D := fun j : d.tests m => E j.val.1
  have lm := lad m h.actual
  have ok : Game.Cuts.Ladders a b (P.node m) D :=
    ⟨fun _ => lm.mu _,fun _ => lm.a _,fun _ => lm.b _,fun _ => lm.c _⟩
  obtain ⟨p,mp,t,tm,hit⟩ := safe (P.initial m h.actual) _ D ok (P.target m)
  let zone := fun y => ∃ r ≤ p, P.node y ⊆ (H t).output r
  let allowed := (↑B : Set Z) ∪ P.stamp '' (↑t : Set c.ToType)
  let cap := t.image P.stamp
  have contained (y) : (↑cap : Set Z) ⊆ P.body y ↔ (↑t : Set c.ToType) ⊆ P.node y := by
    rw [show (↑cap : Set Z) = P.stamp '' (↑t : Set c.ToType) from Finset.coe_image,
      image_subset_iff]
    exact ⟨fun m j k => (P.proj y j).mpr (m k),fun m j k => (P.proj y j).mp (m k)⟩
  have keep : (↑cap : Set Z) ⊆ allowed := by
    rw [show (↑cap : Set Z) = P.stamp '' (↑t : Set c.ToType) from Finset.coe_image]
    exact subset_union_right
  have cut : ∀ y, zone y → y ≠ ⊥ → y < m → ↑cap ⊆ P.body y →
      ∀ j ∈ d.tests m, (V.frame (Cond.plan '' G)).pass m j y := by
    rintro y ⟨r,rp,yr⟩ ny ym cy j hj _
    exact (read m h.mem h.actual j hj y ny ym).mpr
      (hit r rp _ (P.initial y ny) (P.monotone ym.le) ((contained y).mp cy) yr ⟨j,hj⟩)
  have old (x) (hx : x ∈ d.nodes) (nx : x ≠ ⊥) (xm : x ≤ m) :
      ∃ b' : Finset Z, ↑b' ⊆ P.body x ∧ ↑b' ⊆ allowed ∧
        ∀ y, y ≠ ⊥ → y ≤ x → ↑b' ⊆ P.body y →
          ∀ z ∈ d.nodes, m ≤ z → x < z → ∀ j ∈ d.tests z,
            (V.frame (Cond.plan '' G)).pass z j y := by
    obtain ⟨b',bx,bb,pass⟩ := op x hx nx xm
    exact ⟨b',bx,fun _ u => Or.inl (bb u),fun y ny l by' z hz _ => pass y ny l by' z hz⟩
  obtain ⟨g,shield,restricted⟩ := make_shields (zone := zone) h allowed old
    ⟨cap,(contained m).mpr tm,keep,cut⟩
  exact ⟨p,mp,t,tm,g,restricted,fun r rp =>
    ⟨shield.fits,fun x hx xm y yr => shield.safe x hx xm y ⟨r,rp,yr⟩⟩⟩

/-- Direct use with the countable requirements of a chart setup. -/
theorem Setup.along_shields {V : Chart F i P} (u : V.Setup R) (K₀ : Game.Cuts a b c)
    (p₀ : Cond _ R) (d : Stage.Step X Z J) :
    Game.Forced.Along p₀ fun G => ∀ m, Successor.Master (V.frame (Cond.plan '' G)) d m →
      ∃ B : Finset Z, ↑B ⊆ P.body m ∧ (∀ x ∈ d.nodes, x < m → ↑(d.dec x) ⊆ (↑B : Set Z)) ∧
        ∀ H : Finset c.ToType → Skolem.Sparse R c.ToType, Skolem.Safe K₀ H (P.node m) G →
          ∃ p ∈ G, ∃ t : Finset c.ToType, ↑t ⊆ P.node m ∧ ∃ g : X → Finset Z,
            (∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ (↑B : Set Z) ∪ P.stamp '' (↑t : Set c.ToType)) ∧
            ∀ r ≤ p, Shields (V.frame (Cond.plan '' G)) d m
              (fun y => P.node y ⊆ (H t).output r) g := by
  apply (u.along p₀ d).mono
  rintro G _ ⟨E,_,read,pair,lad⟩ m master
  exact V.shields K₀ read pair lad master

end
end Moore.Iteration.Chart
