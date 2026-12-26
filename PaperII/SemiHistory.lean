import PaperII.SemiRelay

/-! # Choosing the outer model after the history

Only countably many requirements are needed, even though a history
has many presentations. Every earlier row set is an initial segment
of the final well order of models. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

variable {c : Codes L} {x y z : History m ok K}

structure Accept (c : Codes L) (m : Model L) (ok : Model L → Prop)
    (x : History m ok K) (U : Model L) : Prop where
  good : ok U
  sub : m ⊆ U
  seen : x.seen ⊆ U
  contains : ∀ n ∈ x.rows, n ⊆ U
  tails : ∀ y ≤ x, ∀ i ∈ y.rows, c.known {n ∈ y.rows | i ≤ n} U

theorem Accept.prev (h : Accept c m ok y U) (l : x ≤ y) : Accept c m ok x U := by
  have b : Stack.Before x y := l
  exact ⟨h.good,h.sub,b.info.trans h.seen,fun _ k => h.contains _ (b.sub k),
    fun z f => h.tails z (f.trans l)⟩

theorem accept (c : Codes L) (a : Often ok) (cnt : m.Countable) (x : History m ok K) :
    ∃ U, Accept c m ok x U := by
  have : Countable x.rows := x.cnt.to_subtype
  have sub := Often.count fun i : x.rows => Often.include_set (x.good _ i.property).1
  have ends := Often.count fun i : x.rows =>
    c.suitable {n ∈ x.rows | i.val ≤ n} (x.cnt.mono (sep_subset _ _))
  have both := Often.count fun i : x.rows => Often.count fun j : x.rows =>
    c.suitable (sectionOf x.rows i.val j.val) (x.cnt.mono (fun _ k => k.1))
  obtain ⟨U,_,g,h,u,w,b,e⟩ := Stack.find (a.and ((Often.include_set cnt).and
    ((Often.include_set x.small).and (sub.and (ends.and both)))))
  refine ⟨U,g,h,u,fun n k => w ⟨n,k⟩,?_⟩
  intro y l i o
  have lt : Stack.Before y x := l
  by_cases q : (x.rows \ y.rows).Nonempty
  · obtain ⟨j,k,min⟩ := x.least _ sdiff_subset q
    have eq : {n ∈ y.rows | i ≤ n} = sectionOf x.rows i j := by
      ext n
      exact ⟨fun t => ⟨lt.sub t.1,t.2,lt.earlier j k.1 k.2 n t.1⟩,
        fun t => ⟨Classical.byContradiction fun f => t.2.2.not_ge (min n ⟨t.1,f⟩),t.2.1⟩⟩
    rw [eq]
    exact e ⟨i,lt.sub o⟩ ⟨j,k.1⟩
  have eq : y.rows = x.rows := Subset.antisymm lt.sub
    (fun n t => Classical.byContradiction fun f => q ⟨n,t,f⟩)
  rw [eq]
  exact b ⟨i,lt.sub o⟩

theorem Accept.active (h : Accept c m ok y U) (l : x ≤ y)
    (know : ∀ s u, K s u → c.known s u)
    {J : Type} [LinearOrder J] [OrderBot J] [Countable J] {M : J → Model L}
    (chain : Chain (Towers.contains m ok) K M) (e : range M = y.rows \ x.rows) :
    Active ok c.records U M ⊥ := by
  have lt : Stack.Before x y := l
  have row (j : J) : M j ∈ y.rows \ x.rows := e ▸ mem_range_self _
  have inside (j) := h.contains _ (row j).1
  have small (a : Set J) : SmallFamily (M '' a) := by
    refine ⟨(to_countable _).image _,?_⟩
    rintro _ ⟨j,_,rfl⟩
    exact chain.count _
  have prior (i k u : J) (a : i ≤ k) (b : k ≤ u) : c.records (M '' Ico i k) (M u) :=
    ⟨small _,know _ _ (chain.prior i k u a b)⟩
  refine ⟨fun _ _ => (chain.good _).1,fun _ _ => chain.count _,fun _ _ => inside _,
    fun _ _ _ w => chain.mono w,fun i k u _ => prior i k u,?_⟩
  intro i _
  refine ⟨⟨small _,?_⟩,fun k o => c.records_mono (prior i k k o le_rfl) (inside k)⟩
  have eq : M '' Ici i = {n ∈ y.rows | M i ≤ n} := by
    ext n
    constructor
    · rintro ⟨j,b,rfl⟩
      exact ⟨(row j).1,chain.mono b⟩
    intro b
    have off : n ∉ x.rows := fun f => (lt.earlier _ (row i).1 (row i).2 n f).not_ge b.2
    obtain ⟨j,rfl⟩ := mem_range.mp (show n ∈ range M by rw [e]; exact ⟨b.1,off⟩)
    rcases le_total i j with a|a
    · exact ⟨j,a,rfl⟩
    exact ⟨i,le_rfl,le_antisymm b.2 (chain.mono a)⟩
  rw [eq]
  exact h.tails _ le_rfl _ (row i).1

def Monitor (W : Run L) (T : MasterTest L) (U : Model L) (x y : History m ok K)
    (A : Set (Stage θ)) (r : Whole L) := ordinary W U A r ∧ oversees T x y A r

theorem improve {H : Set (Whole L)}
    (ct : ∀ n, ok n → Controls W D n)
    (data : ∀ n, ok n → Calls W T c n)
    (f : ∀ n, ok n → Base W T D ok c.records n)
    (know : ∀ s u, K s u → c.known s u)
    (l : x ≤ y) (h : Accept c m ok y U) (u : A ∈ spans m) (v : B ∈ spans m)
    (a : Lower A) (b : Lower B) (ab : A ⊆ B) (bd : B ⊆ D)
    (g : H ∈ groups x.seen) (check : Monitor W T U x y A r) (can : Can W A B H r) :
    ∃ q, Agree A r q ∧ Hull.Bounds W B H q ∧ Monitor W T U x y B q := by
  have fr := f U h.good
  by_cases d : (y.rows \ x.rows).Nonempty
  · obtain ⟨J,ord,wf,cnt,bot,M,z,e⟩ := Stack.difference l d
    have first : M ⊥ ∈ y.rows \ x.rows := e ▸ mem_range_self _
    have k := (z.good ⊥).2
    have seen : H ∈ groups (M ⊥) := (show Stack.Before _ _ from l).has _ first.1 first.2 g
    have r := fr.up ct data (h.active l know z e) (k u) (k v) a b ab bd seen check.1
      (by rw [e]; exact check.2) can
    rw [e] at r
    exact r
  have r := fr.none (ct _ h.good) (data _ h.good) (h.sub u) (h.sub v) a b ab bd
    (h.prev l |>.seen g) check.1 can
  obtain ⟨q,e,k,z,_⟩ := r
  exact ⟨q,e,k,z,fun _ w => (d ⟨_,w⟩).elim⟩

structure Package (W : Run L) (T : MasterTest L) (D : Set (Stage θ)) (c : Codes L)
    (ok : Model L → Prop) (K : Knows (Cell L)) : Prop where
  know : ∀ s u, K s u → c.known s u
  ct : ∀ n, ok n → Controls W D n
  data : ∀ n, ok n → Calls W T c n
  fr : ∀ n, ok n → Base W T D ok c.records n
  common : ∀ i ∈ D, ∀ M : ℕ → Model L, Chain ok K M → i ∈ times (M 0) → Projects W i T M
  zero : ∀ m, ok m → ∀ p, T m ∅ p
  down : Down W T

def relay [Uncountable (Cell L)] (g : Package W T D c ok K) (a : Often ok)
    (k : Suitable K) (t : Start W m) (h : ok m) (b : K ∅ m) :
    Relay t.hull D (History m ok K) where
  knows x := groups x.seen
  add u p := by
    obtain ⟨v,l,y⟩ := Stack.note u (many p)
    exact ⟨v,l,y⟩
  limit := Stack.limit
  support := Accept c m ok
  existsU := accept c a t.count
  prev := fun l v => v.prev l
  master := Monitor W T
  split := by
    intro U x y z l f A p r
    exact ⟨⟨r.1,fun _ m => r.2 _ ⟨(show Stack.Before _ _ from f).sub m.1,m.2⟩⟩,
      r.1,fun _ m => r.2 _ ⟨m.1,fun e => m.2 ((show Stack.Before _ _ from l).sub e)⟩⟩
  start := by
    intro U _ y s _ p
    have z : ordinary W U ∅ p := by
      intro D o d r _
      obtain ⟨v,u,_⟩ := d p
      obtain ⟨w,q,e⟩ := (g.ct U s.good).cl.reflect _ o ⟨v,u⟩
      exact ⟨_,q,e,r,Le.self _ _ _,fun _ v => v.elim⟩
    exact ⟨z,fun n u => g.zero n (y.good n u.1).2.1 p⟩
  lower := fun v l => ⟨ordinary_down v.1 l,fun _ e => g.down (v.2 _ e) l⟩
  upgrade := fun l u _ p _ q i j s w _ h _ d r => improve g.ct g.data g.fr g.know
    l u p q i j s w h d r
  step := by
    intro i e f G d p j x
    have high : Often (contains m ok) := a.and (Often.include_set t.count)
    obtain ⟨y,l,M,c,w,r⟩ := Stack.block x high k t.count ⟨h,Subset.rfl⟩ b
    have u := g.common i f M ⟨fun n => (c.good n).1,c.count,c.mono,c.prior⟩
    have q : i ∈ times (M 0) := by rw [w]; exact e
    have z := u q
    unfold Projects at z
    rw [w] at z
    obtain ⟨J,s,p',a,b⟩ := z G d p j
    exact ⟨y,l,J,s,p',a,fun _ r' lb ma => b _ lb fun n => ma.2 _ (r n)⟩


theorem prepare (f : Inputs W T D c) (zero : Often fun m => ∀ p, T m ∅ p)
    (steps : ∀ i ∈ D, CommonAt W i T) :
    ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧
    Package W T D c ok K := by
  choose good rule o z k using fun i : D => steps _ i.property
  let tag : D → Cell L := fun i => time i.val
  have inj : Function.Injective tag := fun _ _ h => Subtype.ext (time.inj h)
  let K' : Knows (Cell L) := fun u m =>
    c.known u m ∧ ∀ i : D, tag i ∈ m → rule i u m
  obtain ⟨ok,a,p,s,r⟩ := f.prepare ((calls W T c).and (zero.and (visit inj o)))
  have fine : Suitable K' := fun u h =>
    (c.suitable u h).and (visit inj fun i => z i u h)
  refine ⟨ok,K',a,fine,fun _ _ h => h.1,s.control,fun _ h => (p _ h).1,r,?_,
    fun _ h => (p _ h).2.1,f.down⟩
  intro i l M g e
  let j : D := ⟨i,l⟩
  have seen (n) : tag j ∈ M n := g.mono (Nat.zero_le _) e
  exact k j M ⟨fun n => (p _ (g.good n)).2.2 j (seen n),g.count,g.mono,
    fun a b r h l => (g.prior a b r h l).2 j (seen r)⟩

theorem solve [Uncountable (Cell L)] (f : Inputs W T D c) (d : Lower D)
    (zero : Often fun m => ∀ p, T m ∅ p)
    (steps : ∀ i ∈ D, CommonAt W i T) :
    Often fun m : Model L => ∀ p ∈ plans m, ∃ q, Le W D q p ∧
      ∀ E ∈ groups m, Dense W D E → ∃ y ∈ E, y ∈ plans m ∧ Le W D q y := by
  obtain ⟨ok,K,a,k,g⟩ := prepare f zero steps
  have empty := k ∅ countable_empty
  refine ((start W).and (a.and (empty.and (Often.include_one (span (L := L) D))))).mono ?_
  rintro m ⟨t,h,b,r⟩ p y
  exact (relay g a k t h b).total f.coded.valid d r y

end Outer

end
end PaperII.Towers
