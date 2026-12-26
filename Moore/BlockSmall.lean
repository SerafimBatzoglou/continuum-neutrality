import Moore.BlockLabel
import Continuum.IterationCodes

/-!
The small forcing consists of valid finite ground labels. Compression
is surjective and reflects the order. Hence it preserves compatibility,
the chain condition with any extra factor, and the generic readout.
-/
namespace Moore.Mixed.Block
open Set Branches Cardinal
open Continuum (CCC Compatible Cohen)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

variable {T : Template} {Idx V P J : Type} (D : Plan T Idx)
  {τ : Cardinal.{0}}

abbrev Alphabet (J Idx V : Type) := J ⊕ Raw Idx V

theorem raw_size (inf : ℵ₁ ≤ τ) (cards : #Idx ≤ τ) (bits : #V ≤ τ) :
    #(Raw Idx V) ≤ τ := by
  have h := aleph0_lt_aleph_one.le.trans inf
  have f {X : Type} (le : #X ≤ τ) : #(Finset X) ≤ τ :=
    (mk_le_of_surjective List.toFinset_surjective).trans
      ((mk_list_le_max _).trans (max_le h le))
  have num : #ℕ ≤ τ := mk_nat.le.trans h
  have two : #Bool ≤ τ := mk_le_aleph0.trans h
  have tag : #(Tag Idx) ≤ τ :=
    prod h (prod h cards num) (prod h two (level_card.le.trans inf))
  let e (p : Raw Idx V) := (p.branch,p.color,p.bits)
  have inj : Function.Injective e := by
    intro p q eq
    obtain ⟨a,b,c⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    exact Raw.ext a b c
  exact (mk_le_of_injective inj).trans
    (prod h (f tag) (prod h (f (prod h tag num))
      (Continuum.Iteration.ListName.cohen h bits two)))

theorem alphabet_size (inf : ℵ₁ ≤ τ) (ladders : #J ≤ τ) (cards : #Idx ≤ τ)
    (bits : #V ≤ τ) : #(Alphabet J Idx V) ≤ τ := by
  rw [Alphabet,mk_sum,lift_id,lift_id]
  exact (add_le_add ladders (raw_size inf cards bits)).trans_eq
    (add_eq_self (aleph0_lt_aleph_one.le.trans inf))

theorem labels_size (inf : ℵ₁ ≤ τ) (ladders : #J ≤ τ) (cards : #Idx ≤ τ)
    (bits : #V ≤ τ) : #(Option (Alphabet J Idx V)) ≤ τ :=
  option (aleph0_lt_aleph_one.le.trans inf) (alphabet_size inf ladders cards bits)

@[ext] structure Small (V : Type) where
  raw : Raw Idx V
  ok : Valid D raw

instance : Preorder (Small D V) := Preorder.lift (fun y => value D.path y.raw)

instance : OrderTop (Small D V) where
  top := ⟨blank, valid_blank D⟩
  le_top p := show value D.path p.raw ≤ value D.path blank from
    le_top.trans_eq (blank_value D.path).symm

theorem small_size (inf : ℵ₁ ≤ τ) (cards : #Idx ≤ τ) (bits : #V ≤ τ) :
    #(Small D V) ≤ τ :=
  (mk_le_of_injective (show Function.Injective (Small.raw (D := D) (V := V)) from
    fun _ _ => Small.ext)).trans (raw_size inf cards bits)

def compress (p : Full D V) : Small D V := ⟨encode D p,encode_valid D p⟩

theorem onto (root : Roots D) : Function.Surjective (compress D (V := V)) := by
  intro y
  obtain ⟨p,hp⟩ := encode_surj D root y.ok
  exact ⟨p,Small.ext hp⟩

theorem order {p q : Full D V} : compress D p ≤ compress D q ↔ p ≤ q :=
  encode_order D

theorem equiv_compat (root : Roots D) {p q : Full D V} :
    Compatible (compress D p) (compress D q) ↔ Compatible p q := by
  constructor
  · rintro ⟨z,a,b⟩
    obtain ⟨r,rfl⟩ := onto D root z
    exact ⟨r,(order D).mp a,(order D).mp b⟩
  · rintro ⟨r,a,b⟩
    exact ⟨compress D r,(order D).mpr a,(order D).mpr b⟩

theorem small_ccc [Preorder P] (root : Roots D) (cc : CCC (Conditions D P V)) :
    CCC (Small D V × P) := by
  apply FS.ccc_of_pair
  intro I inst f
  choose g hg using fun i => onto D root (f i).1
  obtain ⟨i,j,ne,r,ri,rj⟩ :=
    Fiber.ccc_pair (with_front D cc) (fun i => ((f i).2,g i))
  exact ⟨i,j,ne,(compress D r.2,r.1),
    ⟨((order D).mpr ri.2).trans_eq (hg i),ri.1⟩,
    ⟨((order D).mpr rj.2).trans_eq (hg j),rj.1⟩⟩

theorem finite_ccc [Preorder P] (root : Roots D)
    (sp : ∀ u, Split (neg D u)) (cc : Products D P) :
    CCC (Small D V × P) :=
  small_ccc D root (block_ccc_of_products D sp cc)

def high (k : Idx × ℕ) (α : Level) : Set (Small D V) :=
  compress D '' heightSet D k α

def painted (k : Idx × ℕ) (x : Minus D k) : Set (Small D V) :=
  compress D '' colorSet D k x

def DenseOpen {Y : Type} [Preorder Y] (E : Set Y) :=
  (∀ p, ∃ q ≤ p, q ∈ E) ∧ ∀ p ∈ E, ∀ q ≤ p, q ∈ E

theorem image_dense (root : Roots D) {E : Set (Full D V)} (h : DenseOpen E) :
    DenseOpen (compress D '' E) := by
  constructor
  · intro p
    obtain ⟨a,rfl⟩ := onto D root p
    obtain ⟨b,l,m⟩ := h.1 a
    exact ⟨compress D b,(order D).mpr l,mem_image_of_mem _ m⟩
  · rintro _ ⟨a,m,rfl⟩ q le
    obtain ⟨b,rfl⟩ := onto D root q
    exact mem_image_of_mem _ (h.2 a m b ((order D).mp le))

theorem high_dense (root : Roots D) (normal : Positive.Normal (pos D))
    (k : Idx × ℕ) (α : Level) : DenseOpen (high D (V := V) k α) :=
  image_dense D root ⟨height_dense D normal k α,fun _ h _ le => height_down D h le⟩

theorem painted_dense (root : Roots D) (k : Idx × ℕ) (x : Minus D k) :
    DenseOpen (painted D (V := V) k x) :=
  image_dense D root ⟨color_dense D k x,fun _ h _ le => color_down D h le⟩

theorem readout (root : Roots D) {G : Set (Small D V)}
    (linked : ∀ p ∈ G, ∀ q ∈ G, Compatible p q)
    (h : ∀ k α, ∃ p ∈ G, p ∈ high D k α)
    (c : ∀ k x, ∃ p ∈ G, p ∈ painted D k x)
    (i : Idx) : Run.Block T (D.schedule i) := by
  refine generic D (G := compress D ⁻¹' G) ⟨?_,?_,?_⟩ i
  · intro p hp q hq
    exact (equiv_compat D root).mp (linked _ hp _ hq)
  · intro k α
    obtain ⟨_,m,p,hp,rfl⟩ := h k α
    exact ⟨p,m,hp⟩
  · intro k x
    obtain ⟨_,m,p,hp,rfl⟩ := c k x
    exact ⟨p,m,hp⟩

theorem small_generic (root : Roots D) (normal : Positive.Normal (pos D))
    {G : Set (Small D V)} (dir : DirectedOn (· ≥ ·) G)
    (ground : Set (Set (Small D V)))
    (h : ∀ k α, high D k α ∈ ground)
    (c : ∀ k x, painted D k x ∈ ground)
    (gen : ∀ E ∈ ground, DenseOpen E → ∃ p ∈ G, p ∈ E)
    (i : Idx) : Run.Block T (D.schedule i) := by
  refine readout D root (G := G) ?_
    (fun k α => gen _ (h k α) (high_dense D root normal k α))
    (fun k x => gen _ (c k x) (painted_dense D root k x)) i
  intro p hp q hq
  obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
  exact ⟨r,pr,qr⟩

end
end Moore.Mixed.Block
