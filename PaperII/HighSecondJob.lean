import PaperII.HighSecondTwig

/-! # Paths and temporary colors

The sign of an atom chooses its branch tree. Paint goes on the opposite
tree. A future node above the eventual fusion level is represented in a
finite request by a short initial segment. For a paint request the probe
is a temporary immediate successor, with successor index the color.
-/
namespace PaperII.HighSecond
open Moore.Branches Set
open scoped Classical
noncomputable section

inductive Mark where
  | bit
  | branch (x : Twig)
  | paint (x : Twig) (n : ℕ)

abbrev State (X : Type) := X × Bool → Twig

namespace Mark

def link : Mark → Mark → Prop
  | branch x, branch y => x.Same y ∨ y.Same x
  | paint x n, paint y m => (x = y → n = m) ∧ (n = m → x.Same y ∨ y.Same x → x = y)
  | _, _ => True

theorem symm {x y : Mark} (h : link x y) : link y x := by
  cases x <;> cases y <;> simp only [link] at h ⊢
  · exact h.symm
  exact ⟨fun e => (h.1 e.symm).symm,fun e k => (h.2 e.symm k.symm).symm⟩

theorem refl (x : Mark) : link x x := by
  cases x <;> simp [link,Twig.Same.refl]

def seen (p n : Twig) : Mark → Prop
  | bit => True
  | branch x => x.Near p
  | paint x _ => x.Near n

theorem lower {p n q m : Twig} {x : Mark} (l : p.Near q) (k : n.Near m)
    (h : seen p n x) : seen q m x := by
  cases x with
  | bit => trivial
  | branch _ => exact Twig.Near.trans h l
  | paint _ _ => exact Twig.Near.trans h k

theorem few (p n : Twig) : {x | seen p n x}.Countable := by
  apply (((countable_singleton bit).union ((Twig.orbit p).image branch)).union
    (((Twig.orbit n).prod (countable_univ (α := ℕ))).image (fun a => paint a.1 a.2))).mono
  rintro (_|x|⟨x,k⟩) m
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨x,m,rfl⟩)
  exact Or.inr ⟨(x,k),⟨m,mem_univ _⟩,rfl⟩

end Mark

variable {X : Type}
abbrev Board (X : Type) := Packet X Mark.link
def Seen (p : State X) (a : Atom X Mark) := Mark.seen (p (a.1,a.2.1)) (p (a.1,!a.2.1)) a.2.2
def Extend (p q : State X) := ∀ i, (p i).Near (q i)
def Exact (p q : State X) := ∀ i, (p i).Same (q i)

theorem Seen.lower {p q : State X} {a} (l : Extend p q) (h : Seen p a) : Seen q a :=
  Mark.lower (l _) (l _) h

theorem Exact.extend {p q : State X} (l : Exact p q) : Extend p q :=
  fun i => (l i).near

inductive Job where
  | fixed (a : Mark)
  | follow (x : Twig)
  | avoid (x : Twig) (n : ℕ)

namespace Job

def probe (u v : Twig) : Job → Mark
  | fixed a => a
  | follow x => .branch (x.patch u)
  | avoid x n => .paint ((x.patch v).next n) n

def ready (u v : Twig) : Job → Prop
  | fixed a => Mark.seen u v a
  | follow x => x.Near u
  | avoid x _ => x.Near v

def points (u v : Twig) : Job → Mark → Prop
  | fixed a, b => a = b
  | follow x, .branch y => (x.patch u).Same y
  | avoid x n, .paint y m => n = m ∧ (x.patch v).Same y ∧ v.len < y.len
  | _, _ => False

theorem few (p n : Twig) : {j | ready p n j}.Countable := by
  apply ((((Mark.few p n).image fixed).union ((Twig.orbit p).image follow)).union
    (((Twig.orbit n).prod (countable_univ (α := ℕ))).image (fun a => avoid a.1 a.2))).mono
  rintro (_|x|⟨x,k⟩) m
  · exact Or.inl (Or.inl ⟨_,m,rfl⟩)
  · exact Or.inl (Or.inr ⟨x,m,rfl⟩)
  exact Or.inr ⟨(x,k),⟨m,mem_univ _⟩,rfl⟩

theorem lower {p n q m : Twig} {j : Job} (l : p.Near q) (k : n.Near m)
    (h : ready p n j) : ready q m j := by
  cases j with
  | fixed _ => exact Mark.lower l k h
  | follow _ => exact Twig.Near.trans h l
  | avoid _ _ => exact Twig.Near.trans h k

theorem earlier {p n q m : Twig} {j : Job} {a : Mark} (l : p.Same q) (k : n.Same m)
    (h : points q m j a) : points p n j a := by
  cases j <;> cases a <;> simp only [points] at h ⊢ <;> try assumption
  · exact (Twig.patch_down _ l).trans h
  exact ⟨h.1,(Twig.patch_down _ k).trans h.2.1,k.1.trans_lt h.2.2⟩

theorem permitted {p n q m : Twig} {j : Job} (l : p.Near q) (k : n.Near m)
    (lt : n.len < m.len) (h : ready p n j) : Mark.seen q m (probe p n j) := by
  cases j with
  | fixed a => exact Mark.lower l k h
  | follow x => exact (Twig.patch_near h).trans l
  | avoid x d => exact Twig.next_near ((Twig.patch_near h).trans k) lt d


private theorem fixed_link {p n : Twig} {a b : Mark} {j : Job}
    (h : ready p n (fixed a)) (k : points p n j b)
    (e : Mark.link a b) : Mark.link a (probe p n j) := by
  cases j with
  | fixed c =>
    obtain rfl := (show c = b from k)
    exact e
  | follow x =>
    cases b <;> simp only [points] at k
    cases a <;> simp only [probe,Mark.link,ready,Mark.seen] at h e ⊢
    exact Or.inl (e.elim (fun u => u.of_top k h.1)
      (fun u => k.trans u |>.eq h.1 |>.symm ▸ Twig.Same.refl _))
  | avoid x d =>
    cases b <;> simp only [points] at k
    cases a <;> simp only [probe,Mark.link,ready,Mark.seen] at h e ⊢
    rename_i y c z m
    have lt : z.len < ((x.patch n).next d).len :=
      h.1.trans_lt (Order.lt_succ _)
    constructor
    · exact fun eq => (lt.ne (congrArg Twig.len eq)).elim
    intro eq a
    have below : z.Same (x.patch n) := a.elim
      (fun t => t.of_top (Twig.same_next _ _) h.1) (fun t => (lt.not_ge t.1).elim)
    have zy := e.2 (eq.trans k.1) (Or.inl (below.trans k.2.1))
    exact (k.2.2.not_ge ((congrArg Twig.len zy).ge.trans h.1)).elim

theorem compatible {p n : Twig} {a b : Mark} {j k : Job}
    (h : ready p n j) (h' : ready p n k)
    (pa : points p n j a) (pb : points p n k b)
    (e : Mark.link a b) : Mark.link (probe p n j) (probe p n k) := by
  cases j with
  | fixed x =>
    obtain rfl := (show x = a from pa)
    exact fixed_link h pb e
  | follow x =>
    cases k with
    | fixed y =>
      obtain rfl := (show y = b from pb)
      exact Mark.symm (fixed_link h' pa (Mark.symm e))
    | follow y =>
      cases a <;> cases b <;> simp only [points,Mark.link] at pa pb e
      have eq : x.patch p = y.patch p := e.elim
        (fun t => (pa.trans t).unique pb rfl) (fun t => pa.unique (pb.trans t) rfl)
      exact Or.inl (eq ▸ Twig.Same.refl _)
    | avoid y c => trivial
  | avoid x d =>
    cases k with
    | fixed y =>
      obtain rfl := (show y = b from pb)
      exact Mark.symm (fixed_link h' pa (Mark.symm e))
    | follow y => trivial
    | avoid y c =>
      constructor
      · intro eq
        exact (Twig.next_at (x.patch n) d).symm.trans
          ((congrArg (fun z : Twig => z.val n.len) eq).trans (Twig.next_at (y.patch n) c))
      intro _ m
      exact m.elim (fun t => t.eq le_rfl) (fun t => (t.eq le_rfl).symm)

end Job
end
end PaperII.HighSecond
