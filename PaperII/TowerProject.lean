import PaperII.TowerFusion
import PaperII.TowerStack

/-! # Passing between filters on cuts and filters at an individual letter -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {M : Set (Whole L)} {N : Set (Set (Whole L))} {U : Set (Entry L i)}
  {G : Set (Whole L)} {H : Set (Neutral.Long.Next L i)}

def projected (W : Run L) (i : Stage θ) (U : Set (Entry L i)) (G : Set (Whole L)) :=
  {q | Tag.past q ∈ U ∧ ∃ p ∈ G, (W.before i).le (p.cut i) q}

theorem project_filter (l : Linked M N i U)
    (g : Meets (order W (Iio i)) M N G) :
    Meets (W.before i) (Tag.past ⁻¹' U) (Tag.before ⁻¹' U) (projected W i U G) := by
  have cut (x) (k : x ∈ G) : x.cut i ∈ projected W i U G :=
    ⟨l.cut _ (g.sub k),x,k,(W.before i).le_refl _⟩
  refine ⟨fun _ h => h.1,?_,?_,?_⟩
  · rintro _ ⟨_,p,a,t⟩ _ ⟨_,q,b,z⟩
    obtain ⟨w,m,e,d⟩ := g.directed _ a _ b
    exact ⟨_,cut _ m,(W.before i).le_trans _ _ _ (Le.cut e) t,
      (W.before i).le_trans _ _ _ (Le.cut d) z⟩
  · rintro _ ⟨_,p,a,t⟩ q h k
    exact ⟨h,p,a,(W.before i).le_trans _ _ _ t k⟩
  intro D k d
  obtain ⟨x,a,b⟩ := g.hits _ (l.pull _ k) fun y => by
    obtain ⟨w,b,c⟩ := d (y.cut i)
    exact ⟨w.send,of_cut (by rwa [Plan.restore]),by change w.send.cut i ∈ D; rwa [Plan.restore]⟩
  exact ⟨_,cut x a,b⟩

def raised (M : Set (Whole L)) (H : Set (Neutral.Long.Next L i)) :=
  {x ∈ M | x.view i ∈ H}

theorem raise_filter (l : Linked M N i U) (v : Law (W.before i) (W i)) (top : univ ∈ N)
    (g : Meets (W i) (Tag.next ⁻¹' U) (Tag.after ⁻¹' U) H) :
    Meets (order W (Iic i)) M N (raised M H) := by
  refine ⟨fun _ h => h.1,?_,?_,?_⟩
  · rintro p ⟨_,a⟩ q ⟨_,b⟩
    obtain ⟨x,m,u,t⟩ := g.directed _ a _ b
    obtain ⟨y,k,_,rfl⟩ := l.witness _ top _ (g.sub m) (by
      obtain ⟨z,e⟩ := view_onto x
      exact ⟨z,trivial,e⟩)
    exact ⟨y,⟨k,m⟩,(at_step v).mpr u,(at_step v).mpr t⟩
  · rintro x ⟨_,a⟩ y m h
    exact ⟨m,g.up _ a _ (l.view _ m) ((at_step v).mp h)⟩
  intro D k d
  obtain ⟨x,a,b⟩ := g.hits _ (l.push _ k) (by
    intro z
    obtain ⟨p,rfl⟩ := view_onto z
    obtain ⟨y,m,w⟩ := d p
    exact ⟨_,(at_step v).mp m,mem_image_of_mem _ w⟩)
  obtain ⟨y,m,w,rfl⟩ := l.witness _ k _ (g.sub a) b
  exact ⟨y,⟨m,a⟩,w⟩

theorem paste_view (r q : Whole L) (i : Stage θ) :
    (paste (Iio i) r q).view i = (r.cut i,q.val i) := by
  apply Prod.ext
  · change (paste (Iio i) r q).cut i = r.cut i
    apply Plan.ext
    funext j
    by_cases h : j < i
    · simp [Plan.cut,h,paste]
    simp [Plan.cut,h]
  exact ite_eq_right (lt_irrefl i)

/-- A projection of a tower to the tagged data of one letter. -/
theorem Chain.pull {X Y J : Type} [LinearOrder J] {ok : Set X → Prop}
    {K : Knows X} {m : J → Set X} (h : Chain ok K m)
    {ok' : Set Y → Prop} {K' : Knows Y} {f : Set X → Set Y}
    (mono : Monotone f) (cnt : ∀ a, a.Countable → (f a).Countable)
    (g : ∀ i, ok' (f (m i)))
    (k : ∀ i a, K a (m i) → K' (f '' a) (f (m i))) :
    Chain ok' K' (f ∘ m) := by
  refine ⟨g,fun j => cnt _ (h.count _),mono.comp h.mono,?_⟩
  intro i j r a b
  have t := k r _ (h.prior i j r a b)
  rw [image_image] at t
  exact t

abbrev Model (L : Book θ) := Set (Cell L)
abbrev MasterTest (L : Book θ) := Model L → Set (Stage θ) → Whole L → Prop

def Projects (W : Run L) (i : Stage θ) (T : MasterTest L)
    (M : ℕ → Model L) :=
  ∀ G, Meets (order W (Iio i)) (plans (M 0)) (groups (M 0)) G →
    ∀ p ∈ G, ∃ J, Meets (order W (Iic i)) (plans (M 0)) (groups (M 0)) J ∧ p ∈ J ∧
    ∃ q, ∀ r, Hull.Bounds W (Iio i) G r → (∀ n, T (M (n+1)) (Iio i) r) →
      Hull.Bounds W (Iic i) J (paste (Iio i) r q)

def CommonAt (W : Run L) (i : Stage θ) (T : MasterTest L) : Prop :=
  ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧
    ∀ M : ℕ → Model L, Chain ok K M → Projects W i T M

theorem project_common (v : Law (W.before i) (W i)) {T : MasterTest L}
    {test : Checks (Past L i) (L i)} (h : Common (W.before i) (W i) test)
    (prior : Often fun m => ∀ p, T m (Iio i) p → test (entries m i) (p.cut i)) :
    CommonAt W i T := by
  obtain ⟨ok,k,o,b,g⟩ := h
  let f := fun m : Model L => entries m i
  let K : Knows (Cell L) := fun a m => k (f '' a) (f m)

  have j := (pull_rule (li i) o).and ((linked i).and
    ((Often.include_one (many (L := L) univ)).and prior))
  refine ⟨_,K,j,fun a c => pull_rule (li i) (b _ (c.image f)),?_⟩
  intro M z G t p l
  have a : Chain ok k (f ∘ M) :=
    z.pull (fun _ _ e _ r => e r) (fun _ x => x.preimage (li i))
      (fun n => (z.good n).1) (fun _ _ h => h)
  have link := (z.good 0).2.1
  obtain ⟨H,d,c,u,y⟩ := g _ a _ (project_filter link t) _ (link.view _ (t.sub l))
    ⟨link.cut _ (t.sub l),p,l,(W.before i).le_refl _⟩
  obtain ⟨q,e⟩ := view_onto (L := L) (i := i) (p.cut i,u)
  refine ⟨raised (plans (M 0)) H,raise_filter link v (z.good 0).2.2.1 d,⟨t.sub l,c⟩,q,?_⟩
  intro r lb m w k
  apply (at_step v).mpr
  rw [paste_view,show q.val i = u from congrArg Prod.snd e]
  apply y _ _ _ _ k.2
  · rintro _ ⟨_,p,v,w⟩
    exact (W.before i).le_trans _ _ _ (lb p v).cut w
  exact fun n => (z.good (n+1)).2.2.2 r (m n)

end
end PaperII.Towers
