import PaperII.TowerMix

/-! # Fusion with cuts that depend on prefix decisions

At a node choose one of a predense family of stronger prefixes.
Each choice commits a possibly different interval of letters. The
new supports lie in a fixed countable set. We will mix only on the
interval where a letter is first prescribed. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {X : Type}
namespace Branching

structure Process (W : Run L) (B : Set (Stage θ)) (X : Type) where
  cut : X → Set (Stage θ)
  start : X → Whole L
  goal : X → Whole L
  depth : X → ℕ
  need : X → ℕ → Whole L → Prop
  next : X → X → Prop
  times : Set (Stage θ)
  small : times.Countable
  number : Stage θ → ℕ
  low : ∀ x, Lower (cut x)
  sub : ∀ x, cut x ⊆ B
  init : ∀ x, Le W (cut x) (start x) (goal x)
  grow : ∀ {x y}, next x y → cut x ⊆ cut y
  more : ∀ {x y}, next x y → depth x < depth y
  prev : ∀ {x y}, next x y → Le W (cut x) (start y) (start x)
  localize : ∀ {x y}, next x y → Solo.Restricted (cut x) (cut y) times (start y)
  early : ∀ {x y}, next x y → ∀ i ∈ B, number i ≤ depth x → (goal x).val i ≠ none → i ∈ cut y
  shrink : ∀ {x y}, next x y → Le W B (paste (cut x) (start y) (goal y)) (goal x)
  meet : ∀ {x y}, next x y → ∀ k ≤ depth x, ∀ w,
    Le W B w (paste (cut x) (start y) (goal y)) → need x k w
  inherit : ∀ {x y}, next x y → ∀ k w, Le W B w (paste (cut x) (start y) (goal y)) →
    need y k w → need x k w
  regular : ∀ x k w, (∀ v, Le W B v w → ∃ t, Le W B t v ∧ need x k t) → need x k w
  progress : ∀ x r, Le W (cut x) r (start x) → ∃ y, next x y ∧ Le W (cut x) (start y) r

variable {G : Process W B X} {x y z : X}

structure Tree (G : Process W B X) where
  edge : X → X → Prop
  step : ∀ {x y}, edge x y → G.next x y
  unique : ∀ {x y z}, edge x y → edge x z → ∀ t,
    Le W (G.cut x) t (G.start y) → Le W (G.cut x) t (G.start z) → y = z
  dense : ∀ x r, Le W (G.cut x) r (G.start x) →
    ∃ y, edge x y ∧ ∃ u, Le W (G.cut x) u r ∧ Le W (G.cut x) u (G.start y)

theorem tree (G : Process W B X) : Nonempty (Tree G) := by
  have each (x) : ∃ E : Set X, (∀ y ∈ E, G.next x y) ∧
      (∀ y ∈ E, ∀ z ∈ E, ∀ t, Le W (G.cut x) t (G.start y) →
        Le W (G.cut x) t (G.start z) → y = z) ∧
      ∀ r, Le W (G.cut x) r (G.start x) →
        ∃ y ∈ E, ∃ u, Le W (G.cut x) u r ∧ Le W (G.cut x) u (G.start y) := by
    let _ := order W (G.cut x)
    obtain ⟨S,b,a,m⟩ := antichain (G.start '' {y | G.next x y})
    choose f hf using (show ∀ t : S, ∃ y, G.next x y ∧ G.start y = t.val from fun t => b t.property)
    refine ⟨range f,by rintro _ ⟨t,rfl⟩; exact (hf t).1,?_,?_⟩
    · rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ v h k
      rw [(hf t).2] at h
      rw [(hf u).2] at k
      exact congrArg f (Subtype.ext (Classical.byContradiction fun ne =>
        a t.property u.property ne ⟨v,h,k⟩))
    intro r h
    obtain ⟨y,n,l⟩ := G.progress x r h
    obtain ⟨t,u,v,j,k⟩ := m _ (mem_image_of_mem G.start n)
    exact ⟨f ⟨t,u⟩,mem_range_self _,v,Le.trans j l,by rw [(hf _).2]; exact k⟩
  choose e he using each
  exact ⟨⟨fun x y => y ∈ e x,fun {x y} h => (he x).1 y h,
    fun {x y z} h k => (he x).2.1 y h z k,fun x => (he x).2.2⟩⟩

namespace Tree
variable {F : Tree G}

inductive Path (F : Tree G) : X → X → Prop
  | root {x : X} : Path F x x
  | step {x y z : X} : F.edge x y → Path F y z → Path F x z

theorem Path.grow (h : F.Path x y) : G.cut x ⊆ G.cut y ∧
    Le W (G.cut x) (G.start y) (G.start x) := by
  induction h with
  | root => exact ⟨Subset.rfl,Le.self _ _ _⟩
  | step k _ ih =>
    have u := F.step k
    exact ⟨(G.grow u).trans ih.1,(ih.2.sub (G.grow u)).trans (G.prev u)⟩

theorem Path.extend (h : F.Path x y) (e : F.edge y z) : F.Path x z := by
  induction h with
  | root => exact .step e .root
  | step k _ ih => exact .step k (ih e)

def Hit (F : Tree G) (x : X) (i : Stage θ) (y z : X) :=
  F.Path x y ∧ F.edge y z ∧ i ∉ G.cut y ∧ i ∈ G.cut z

theorem Path.first {v : X} {t : Whole L} (h : F.Path x y) (e : F.edge y z)
    (m : i ∉ G.cut y) (l : Le W (Iio i) t (trim (G.cut y) (G.start z)))
    (f : F.edge x v) (k : Le W (G.cut x) t (G.start v)) :
    (y = x ∧ z = v) ∨ F.Path v y := by
  have b : Le W (G.cut y) t (G.start z) :=
    (l.sub (before_missing (G.low y) m)).trans ((paste_agree _ _ _).le _ (G.low y))
  cases h with
  | root => exact Or.inl ⟨rfl,F.unique e f _ b k⟩
  | step w g =>
    have u := (b.trans (G.prev (F.step e))).sub g.grow.1 |>.trans g.grow.2
    have a := F.unique w f _ (u.sub (G.grow (F.step w))) k
    exact .inr (a ▸ g)

theorem distinct {t : Whole L} (h : F.Path x y) (e : F.edge y z)
    (m : i ∉ G.cut y) (n : i ∈ G.cut z)
    (l : Le W (Iio i) t (trim (G.cut y) (G.start z)))
    {u v : X} (w : F.Hit x i u v)
    (k : Le W (Iio i) t (trim (G.cut u) (G.start v))) : y = u ∧ z = v := by
  induction h with
  | root =>
    have b := (l.sub (before_missing (G.low _) m)).trans ((paste_agree _ _ _).le _ (G.low _))
    rcases w.1.first w.2.1 w.2.2.1 k e b with ⟨rfl,rfl⟩|g
    · exact ⟨rfl,rfl⟩
    exact (w.2.2.1 (g.grow.1 n)).elim
  | step d p ih =>
    have b := (l.sub (before_missing (G.low _) m)).trans ((paste_agree _ _ _).le _ (G.low _))
    have a := (b.trans (G.prev (F.step e))).sub p.grow.1 |>.trans p.grow.2
    rcases w.1.first w.2.1 w.2.2.1 k d (a.sub (G.grow (F.step d))) with ⟨rfl,rfl⟩|g
    · exact (m (p.grow.1 w.2.2.2)).elim
    exact ih e m l ⟨g,w.2⟩

def Commits (F : Tree G) (x : X) (u : Letter L i) :=
  ∀ y z, F.Hit x i y z → ∀ w, Le W (G.cut y) w (G.start z) →
    (W i).le (w.cut i,u) (w.cut i,(G.start z).val i)

theorem letter (F : Tree G) (x : X) (cd : Coded W B) (b : Lower B) (m : i ∈ B) :
    ∃ u : Letter L i, F.Commits (i := i) x u := by
  obtain ⟨X',H,c,e⟩ := cd i m
  let _ := W.before i
  let S := {v : X × X | F.Hit x i v.1 v.2}
  let g := fun t : S => (trim (G.cut t.val.1) (G.start t.val.2)).cut i
  have single (t u : S) {r} (l : r ≤ g t) (h : r ≤ g u) : t = u := by
    have a := t.property
    have y := distinct (i := i) (t := r.send) a.1 a.2.1 a.2.2.1 a.2.2.2
      (of_cut (by rw [Plan.restore]; exact l)) u.property (of_cut (by rw [Plan.restore]; exact h))
    exact Subtype.ext (Prod.ext y.1 y.2)
  have anti : (range g).Pairwise Incompatible := by
    rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ h ⟨r,l,k⟩
    exact h (congrArg g (single t u l k))
  choose k hk using (show ∀ y : range g, ∃ t, g t = y.val from fun y => y.property)
  obtain ⟨a,ha⟩ := combine c _ anti (fun y => (G.start (k y).val.2).val i)
  refine ⟨a,?_⟩
  intro y z h r l
  let t : S := ⟨(y,z),h⟩
  let v : range g := ⟨g t,mem_range_self _⟩
  have eq : k v = t := single _ _ (r := g t) (le_of_eq (hk v).symm) le_rfl
  have o := ha v
  rw [eq] at o
  have lt : r.cut i ≤ v.val :=
    (trim_le (fun j w => cd.valid j (b _ m w)) (G.low _) (lower_io i) l).cut
  rw [e]
  exact ⟨le_rfl,fun _ u => o.2 _ (u.trans lt)⟩

theorem mix_all (F : Tree G) (x : X) (cd : Coded W B) (b : Lower B) :
    ∃ q : Whole L, ∀ i ∈ B, F.Commits (i := i) x (q.val i) := by
  have each (i) : ∃ u : Letter L i, (i ∉ G.times → u = none) ∧ (i ∈ B → F.Commits (i := i) x u) := by
    by_cases h : i ∈ B ∧ i ∈ G.times
    · obtain ⟨u,v⟩ := F.letter x cd b h.1
      exact ⟨u,fun k => (k h.2).elim,fun _ => v⟩
    refine ⟨none,fun _ => rfl,?_⟩
    intro m y z j w _
    rw [G.localize (F.step j.2.1) i j.2.2.2 j.2.2.1 (fun t => h ⟨m,t⟩)]
  choose a d g using each
  exact ⟨⟨a,G.small.mono (fun i h => Classical.byContradiction fun k => h (d i k)),
    subset_univ _⟩,g⟩

end Tree
end Branching

end
end PaperII.Towers
