import Moore.ForcedGame
import Moore.OrdinalGame

/-!
# Simultaneous finite wins from master conditions

The terminal rule tests all potential outputs of finite sets of stamps.
Only one step of the rule is used. Its closure assumption is imposed on
auxiliary master conditions, which can be chosen below any given prefix.
-/
namespace Moore.Game.Forced
open Reading Cardinal Set Ordinal Continuum
noncomputable section
variable {Q : Type} [Preorder Q] {a b c : O} {κ : Cardinal.{0}}
  (K : Cuts a b c)

abbrev Requests (Q X : Type) := Q → Finset X → Set X
abbrev State (a b c : O) := Position a.ToType b.ToType c.ToType
abbrev Points (a b c : O) := Triple a.ToType b.ToType c.ToType

def seeds (ν : I) (s : State a b c) :=
  K.pins ν s.1.pts s.2.1.pts s.2.2.pts

def pool (R : Requests Q c.ToType) (ν : I) (s : State a b c) (q : Q) : Set c.ToType :=
  {x | ∃ r ≤ q, ∃ t, ↑t ⊆ seeds K ν s ∧ x ∈ R r t}

def pay (R : Requests Q c.ToType) (ν : I) (s : State a b c) (q : Q) : Prop :=
  let X := K.dom (pool K R ν s q)
  X.mu ⊆ Iio ν ∧ (∀ x ∈ X.a, x ∉ s.1.gaps) ∧
    (∀ x ∈ X.b, x ∉ s.2.1.gaps) ∧ (∀ x ∈ X.c, x ∉ s.2.2.gaps)

variable (R : Requests Q c.ToType)

theorem pay_down (ν : I) : PayDown (pay K R ν) := by
  intro s u v le h
  have sub : pool K R ν s v ⊆ pool K R ν s u := by
    rintro _ ⟨r,h,m⟩
    exact ⟨r,h.trans le,m⟩
  exact ⟨fun _ m => h.1 (sub m),fun x m => h.2.1 x (sub m),
    fun x m => h.2.2.1 x (sub m),fun x m => h.2.2.2 x (sub m)⟩

theorem pay_weak (ν : I) : PayWeak (pay K R ν) := by
  intro s t w q h
  have eq : pool K R ν s q = pool K R ν t q := by
    simp only [pool,seeds,w.1.1,w.2.1.1,w.2.2.1]
  unfold pay
  rw [eq]
  exact ⟨h.1,fun x hx g => h.2.1 x hx (w.1.2.2 g),fun x hx g => h.2.2.1 x hx (w.2.1.2.2 g),
    fun x hx g => h.2.2.2 x hx (w.2.2.2.2 g)⟩

/-- The prefix form of properness used here. The set may depend on
the original condition and on the pointwise club tests. -/
def Protects : Prop :=
  ∀ (Z : Set c.ToType), Z.Countable →
    ∀ f : c.ToType → I → I, ∀ i : I, ∀ p : Q, ∃ q ≤ p, ∃ ν > i,
    ∃ Y : Set c.ToType, Z ⊆ Y ∧ Limit ν ∧ (K.dom Y).mu = Iio ν ∧
      (∀ x ∈ Y, ∀ j < ν, f x j < ν) ∧
      ∀ r ≤ q, ∀ t, ↑t ⊆ Y → R r t ⊆ Y

omit [Preorder Q] in
theorem clubs {k : O} (le : k ≤ c) {H : ℕ → I → Track k.ToType}
    (h : ∀ n, Supported (H n)) (z : c.ToType) :
    ClubFor (fun ν => ∀ n x, up le x = z → x ∉ (H n ν).gaps) := by
  by_cases e : ∃ x, up le x = z
  · obtain ⟨x,rfl⟩ := e
    apply ClubFor.countable
    intro n
    exact (avoid (h n) x).mono fun _ m y eq => (up_mono le).injective eq ▸ m
  exact ClubFor.all fun _ _ x eq => (e ⟨x,eq⟩).elim

def Starts : Prop :=
  ∀ i : I, ∀ p : Q, ∃ q ≤ p, ∃ ν > i, ∀ n, win (pay K R ν) initial n q

theorem starts (cc : ChainCondition κ Q) (sm : κ ≤ Order.cof a.ToType)
    (pr : Protects K R) : Starts K R := by
  choose H stable wins using diagonal K.sizes cc sm (pay K R) (pay_down K R) (pay_weak K R)
  choose x fx ex using fun n => (stable n).1.fixed
  choose y fy ey using fun n => (stable n).2.1.fixed
  choose z fz ez using fun n => (stable n).2.2.fixed
  let Z := ⋃ n, up K.a_le '' x n ∪ up K.b_le '' y n ∪ up (le_refl c) '' z n
  have count : Z.Countable := countable_iUnion fun n =>
    ((((fx n).image _).union ((fy n).image _)).union ((fz n).image _)).countable
  choose f hf using fun w => (clubs K.a_le (fun n => (stable n).1) w).and
    ((clubs K.b_le (fun n => (stable n).2.1) w).and
      (clubs (le_refl c) (fun n => (stable n).2.2) w))
  intro i p
  obtain ⟨q,le,ν,lt,Y,inY,lim,mu,closed,resp⟩ := pr Z count f i p
  refine ⟨q,le,ν,lt,fun n => wins n _ _ ?_⟩
  have sub : pool K R ν (H n ν) q ⊆ Y := by
    rintro _ ⟨r,hr,t,ht,m⟩
    apply resp r hr t _ m
    apply ht.trans
    simp only [seeds,Cuts.pins,ex,ey,ez]
    apply union_subset _ ((subset_iUnion _ n).trans inY)
    exact image_subset_iff.mpr (show Iio ν ⊆ (K.dom Y).mu from mu.ge)
  refine ⟨(preimage_mono sub).trans mu.le,?_,?_,?_⟩
  · exact fun u hu => (hf _ ν lim (closed _ (sub hu))).1 n u rfl
  · exact fun u hu => (hf _ ν lim (closed _ (sub hu))).2.1 n u rfl
  · exact fun u hu => (hf _ ν lim (closed _ (sub hu))).2.2 n u rfl

end
end Moore.Game.Forced
