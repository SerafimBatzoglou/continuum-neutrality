import PaperII.HighSecondGhost

/-! # Finite requests at a stage of the fusion

All requests below a fixed history are countable in number. A request
can be processed without knowledge of the final external diagram. If
the probes fail coherence there is no such diagram to handle.
-/
namespace PaperII.HighSecond
open Moore.Branches Set
open scoped Classical
noncomputable section
variable {X : Type}

abbrev Request (X : Type) := Finset (Atom X Job)
namespace Request

def possible (p : State X) (b : Finset (X × Bool)) (a : Atom X Job) :=
  (a.1,a.2.1) ∈ b ∧ Job.ready (p (a.1,a.2.1)) (p (a.1,!a.2.1)) a.2.2
def Ready (p : State X) (b : Finset (X × Bool)) (h : Request X) :=
  ∀ a ∈ h, possible p b a

def fill (p : State X) (a : Atom X Job) : Atom X Mark :=
  (a.1,a.2.1,Job.probe (p (a.1,a.2.1)) (p (a.1,!a.2.1)) a.2.2)

def matchAt (p : State X) (a : Atom X Job) (z : Atom X Mark) :=
  a.1 = z.1 ∧ a.2.1 = z.2.1 ∧ Job.points (p (a.1,a.2.1)) (p (a.1,!a.2.1)) a.2.2 z.2.2

def Tracks (p : State X) (h : Request X) (s : Board X) :=
  (∀ a ∈ h, ∃ z ∈ s.data, matchAt p a z) ∧ ∀ z ∈ s.data, ∃ a ∈ h, matchAt p a z

def Legal (p : State X) (h : Request X) :=
  ∃ s : Board X, s.data = h.image (fill p)

variable {p q : State X} {b : Finset (X × Bool)} {h : Request X} {s : Board X}

theorem few (p : State X) (b : Finset (X × Bool)) : {h | Ready p b h}.Countable := by
  have count : {a | possible p b a}.Countable := by
    apply (b.countable_toSet.biUnion fun z _ =>
      (Job.few (p z) (p (z.1,!z.2))).image (fun j => (z.1,z.2,j))).mono
    exact fun a m => mem_iUnion₂.mpr ⟨_,m.1,_,m.2,rfl⟩
  refine MapsTo.countable_of_injOn (f := fun h : Request X => (h : Set (Atom X Job)))
    ?_ Finset.coe_injective.injOn (countable_ofPred_finite_subset count)
  exact fun h m => ⟨h.finite_toSet,fun _ a => m _ a⟩

theorem Ready.lower (r : Ready p b h) (l : Extend p q) : Ready q b h :=
  fun _ m => ⟨(r _ m).1,Job.lower (l _) (l _) (r _ m).2⟩

theorem Tracks.legal (tr : Tracks p h s) (rd : Ready p b h) : Legal p h := by
  refine ⟨⟨h.image (fill p),?_⟩,rfl⟩
  intro a ha z hz eq
  obtain ⟨⟨x,d,j⟩,m,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨y,e,k⟩,n,rfl⟩ := Finset.mem_image.mp hz
  change x = y at eq
  subst y
  obtain ⟨⟨u,f,w⟩,mw,g,i,pa⟩ := tr.1 _ m
  obtain ⟨⟨v,t,r⟩,mr,l,a,pb⟩ := tr.1 _ n
  simp only at g i l a
  subst u f v t
  obtain ⟨same,ok⟩ := s.valid _ mw _ mr rfl
  change d = e at same
  subst e
  exact ⟨rfl,Job.compatible (rd _ m).2 (rd _ n).2 pa pb ok⟩

theorem Ready.fit (rd : Ready p b h) (l : Extend p q)
    (gt : ∀ i, i.1 ∈ b.image Prod.fst → (p i).len < (q i).len) {t : Board X} (eq : t.data = h.image (fill p)) :
    t.pins ⊆ b ∧ ∀ a ∈ t.data, Seen q a := by
  constructor
  · intro a ha
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp ha
    rw [eq] at m
    obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp m
    exact (rd _ k).1
  intro a m
  rw [eq] at m
  obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp m
  exact Job.permitted (l _) (l _) (gt (v.1,!v.2.1) (Finset.mem_image.mpr ⟨_,(rd _ k).1,rfl⟩)) (rd _ k).2

theorem Tracks.compatible {b : Finset (X × Bool)} {t : Board X}
    (tr : Tracks q h s) (r : Ready p b h)
    (l : Exact p q) (sub : h.image (fill p) ⊆ t.data)
    (ok : Answered p q t) : Continuum.Compatible s t := by
  have common (x) (m : x ∈ s.data) (y) (n : y ∈ t.data) (e : x.1 = y.1) :
      x.2.1 = y.2.1 ∧ Mark.link x.2.2 y.2.2 := by
    obtain ⟨⟨u,d,j⟩,g,a,k,f⟩ := tr.2 _ m
    obtain ⟨x,c,z⟩ := x
    obtain ⟨y,h',w⟩ := y
    simp only at a k e
    subst u c y
    obtain ⟨eq,law⟩ := t.valid _ (sub (Finset.mem_image_of_mem (fill p) g)) _ n rfl
    change d = h' at eq
    subst h'
    exact ⟨rfl,Job.keep (l _) (l _) (r _ g).2 f law (ok _ n)⟩
  refine ⟨⟨s.data ∪ t.data,?_⟩,Finset.subset_union_left,Finset.subset_union_right⟩
  intro a m z k e
  rcases Finset.mem_union.mp m with m|m <;> rcases Finset.mem_union.mp k with k|k
  · exact s.valid _ m _ k e
  · exact common _ m _ k e
  · have w := common _ k _ m e.symm
    exact ⟨w.1.symm,Mark.symm w.2⟩
  exact t.valid _ m _ k e

end Request

namespace Twig

theorem prepare {δ : Level} (lim : Order.IsSuccLimit δ)
    {u : ℕ → Twig} {y r z : Twig}
    (top : y.len = δ) (low : ∀ k, (u k).len < δ)
    (full : ∀ i < δ, ∃ k, i ≤ (u k).len)
    (pre : ∀ k, (u k).Same y) (inc : y.Near r) (seen : z.Near r) :
    (∃ k, z.Near (u k)) ∨
      ∃ k, ∃ a : Twig, a.Near (u k) ∧ ∀ j, (a.patch (u j)).Same z ∧ (u j).len < z.len := by
  rcases lt_or_ge z.len δ with h|h
  · obtain ⟨k,l⟩ := full _ h
    exact Or.inl ⟨k,seen.of_top ((pre k).near.trans inc) l⟩
  have tr := take_same h
  have d : (z.take δ).Near y := (tr.near.trans seen).of_top inc top.ge
  obtain ⟨a,ay,m,e⟩ := short_patch d top.le (top.symm ▸ lim)
  obtain ⟨k,l⟩ := full _ (m.trans_eq top)
  exact Or.inr ⟨k,a,ay.of_top (pre k).near l,fun j =>
    ⟨(patch_down a (pre j)).trans (by rw [e]; exact tr),(low j).trans_le h⟩⟩

end Twig

structure Fusion (p : ℕ → State X) (b : Finset (X × Bool)) (q : State X) (δ : Level) : Prop where
  limit : Order.IsSuccLimit δ
  grows : ∀ k l, k ≤ l → Exact (p k) (p l)
  pre : ∀ k, Exact (p k) q
  top : ∀ i, i.1 ∈ b.image Prod.fst → (q i).len = δ
  low : ∀ i, i.1 ∈ b.image Prod.fst → ∀ k, (p k i).len < δ
  full : ∀ i, i.1 ∈ b.image Prod.fst → ∀ j < δ, ∃ k, j ≤ (p k i).len

namespace Fusion
open Request
variable {p : ℕ → State X} {b : Finset (X × Bool)} {q r : State X} {δ : Level}

theorem one (f : Fusion p b q δ) (l : Extend q r)
    {a : Atom X Mark} (pin : (a.1,a.2.1) ∈ b) (seen : Seen r a) :
    ∃ k z, possible (p k) b z ∧ ∀ j, matchAt (p j) z a := by
  obtain ⟨x,d,m⟩ := a
  have h (e : Bool) : (x,e).1 ∈ b.image Prod.fst := Finset.mem_image.mpr ⟨_,pin,rfl⟩
  cases m with
  | bit => exact ⟨0,(x,d,.fixed .bit),⟨pin,trivial⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
  | branch y =>
    rcases Twig.prepare (u := fun k => p k (x,d)) (z := y) f.limit (f.top _ (h _))
        (f.low _ (h _)) (f.full _ (h _)) (fun k => f.pre k _) (l _) seen with ⟨k,m⟩|⟨k,z,m,g⟩
    · exact ⟨k,(x,d,.fixed (.branch y)),⟨pin,m⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
    exact ⟨k,(x,d,.follow z),⟨pin,m⟩,fun j => ⟨rfl,rfl,(g j).1⟩⟩
  | paint y n =>
    rcases Twig.prepare (u := fun k => p k (x,!d)) (z := y) f.limit (f.top _ (h _))
        (f.low _ (h _)) (f.full _ (h _)) (fun k => f.pre k _) (l _) seen with ⟨k,m⟩|⟨k,z,m,g⟩
    · exact ⟨k,(x,d,.fixed (.paint y n)),⟨pin,m⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩
    exact ⟨k,(x,d,.avoid z n),⟨pin,m⟩,fun j => ⟨rfl,rfl,rfl,g j⟩⟩

theorem project (f : Fusion p b q δ) (l : Extend q r) {s : Board X}
    (pins : s.pins ⊆ b) (ok : ∀ a ∈ s.data, Seen r a) :
    ∃ k h, Ready (p k) b h ∧ ∀ j, Tracks (p j) h s := by
  choose n z valid track using fun a : s.data => f.one l (pins (Packet.pin a.property))
    (ok _ a.property)
  obtain ⟨k,hk⟩ := (finite_range n).exists_le
  refine ⟨k,s.data.attach.image z,?_,?_⟩
  · intro a m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
    have u := (f.grows _ k (hk _ (mem_range_self x))).extend
    exact ⟨(valid x).1,Job.lower (u _) (u _) (valid x).2⟩
  intro j
  constructor
  · intro a m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨x,x.property,track x j⟩
  exact fun a m => ⟨z ⟨a,m⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),track _ j⟩

end Fusion
end
end PaperII.HighSecond
