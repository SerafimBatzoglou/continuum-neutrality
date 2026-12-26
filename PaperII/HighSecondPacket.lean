import PaperII.HighSecondChain

/-! # Finite sets of branch and specialization instructions

A site labels a pair of trees. The side selected at a site is unique
throughout a compatible family. An instruction may record the selected
bit alone, a node on the positive side or a color on the negative side.
The order remembers every instruction, so its comparison never needs a
decision about a future tree.
-/
namespace PaperII.HighSecond
open Set
open scoped Classical
noncomputable section

abbrev Atom (X Z : Type) := X × Bool × Z

structure Packet (X : Type) {Z : Type} (R : Z → Z → Prop) where
  data : Finset (Atom X Z)
  valid : ∀ a ∈ data, ∀ b ∈ data, a.1 = b.1 → a.2.1 = b.2.1 ∧ R a.2.2 b.2.2

variable {X Z : Type} {R : Z → Z → Prop}

def Split (s : Finset (X × Bool)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a.2 = b.2

namespace Packet

instance : PartialOrder (Packet X R) where
  le p q := q.data ⊆ p.data
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h k := Finset.Subset.trans k h
  le_antisymm := by
    rintro ⟨a,_⟩ ⟨b,_⟩ h l
    obtain rfl := Finset.Subset.antisymm (show a ⊆ b from l) h
    rfl

instance : OrderTop (Packet X R) where
  top := ⟨∅,by simp⟩
  le_top _ := Finset.empty_subset _

theorem top_data : (⊤ : Packet X R).data = ∅ := rfl

def sites (p : Packet X R) : Finset X := p.data.image Prod.fst
def pins (p : Packet X R) : Finset (X × Bool) :=
  p.data.image fun a => (a.1,a.2.1)

theorem admits {p : Packet X R} {a} (h : a ∈ p.data) : a.1 ∈ p.sites :=
  Finset.mem_image_of_mem _ h

theorem pin {p : Packet X R} {a} (h : a ∈ p.data) : (a.1,a.2.1) ∈ p.pins :=
  Finset.mem_image_of_mem (fun a : Atom X Z => (a.1,a.2.1)) h

theorem split (p : Packet X R) : Split p.pins := by
  intro a ha b hb e
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,n,rfl⟩ := Finset.mem_image.mp hb
  exact (p.valid x m y n e).1

def cut (p : Packet X R) (s : Finset X) : Packet X R where
  data := p.data.filter (fun a => a.1 ∈ s)
  valid := fun x h y k => p.valid x (Finset.mem_filter.mp h).1 y (Finset.mem_filter.mp k).1

theorem cut_le (p : Packet X R) (s : Finset X) : p ≤ p.cut s :=
  Finset.filter_subset _ _

theorem cut_in {p : Packet X R} {s : Finset X} {a} (h : a ∈ p.data) (m : a.1 ∈ s) :
    a ∈ (p.cut s).data := Finset.mem_filter.mpr ⟨h,m⟩

theorem cut_pins (p : Packet X R) (s : Finset X) :
    (p.cut s).pins ⊆ s ×ˢ (Finset.univ : Finset Bool) := by
  intro b m
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h).2,Finset.mem_univ _⟩

def join (p q : Packet X R) (h : Continuum.Compatible p q) : Packet X R where
  data := p.data ∪ q.data
  valid := by
    obtain ⟨k,kp,kq⟩ := h
    have sub : p.data ∪ q.data ⊆ k.data := Finset.union_subset kp kq
    exact fun a m b n => k.valid a (sub m) b (sub n)

theorem join_left (p q : Packet X R) (h : Continuum.Compatible p q) : join p q h ≤ p :=
  Finset.subset_union_left
theorem join_right (p q : Packet X R) (h : Continuum.Compatible p q) : join p q h ≤ q :=
  Finset.subset_union_right

theorem join_pins (p q : Packet X R) (h : Continuum.Compatible p q) :
    (join p q h).pins = p.pins ∪ q.pins := Finset.image_union ..

theorem from_root {p q : Packet X R} {s : Finset X} (dis : p.sites ∩ q.sites ⊆ s)
    (h : Continuum.Compatible (p.cut s) (q.cut s)) : Continuum.Compatible p q := by
  obtain ⟨z,l,r⟩ := h
  have ok : ∀ a ∈ p.data ∪ q.data, ∀ b ∈ p.data ∪ q.data,
      a.1 = b.1 → a.2.1 = b.2.1 ∧ R a.2.2 b.2.2 := by
    intro a ha b hb e
    rcases Finset.mem_union.mp ha with m|m <;> rcases Finset.mem_union.mp hb with n|n
    · exact p.valid _ m _ n e
    · have ma := dis (Finset.mem_inter.mpr ⟨admits m,e.symm ▸ admits n⟩)
      exact z.valid _ (l (cut_in m ma)) _ (r (cut_in n (e ▸ ma))) e
    · have ma := dis (Finset.mem_inter.mpr ⟨e.symm ▸ admits n,admits m⟩)
      exact z.valid _ (r (cut_in m ma)) _ (l (cut_in n (e ▸ ma))) e
    exact q.valid _ m _ n e
  exact ⟨⟨_,ok⟩,Finset.subset_union_left,Finset.subset_union_right⟩

theorem apart {p q : Packet X R} (dis : ∀ a ∈ p.data, ∀ b ∈ q.data, a.1 ≠ b.1) :
    Continuum.Compatible p q := by
  apply from_root (s := ∅)
  · intro x m
    obtain ⟨k,l⟩ := Finset.mem_inter.mp m
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨b,n,e⟩ := Finset.mem_image.mp l
    exact (dis a h b n e.symm).elim
  exact ⟨⊤,by change (p.cut ∅).data ⊆ _; simp [cut],by change (q.cut ∅).data ⊆ _; simp [cut]⟩

end Packet

open Moore Moore.Iteration Moore.Traces
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}

/-- The preparation must have decided the history in each instruction. -/
structure Record (F : Language A L W B) (X Z : Type) where
  seen : Plan A L → Atom X Z → Prop
  down : ∀ {p q a}, Through F 1 q p → seen p a → seen q a

namespace Record
variable (D : Record F X Z)

def Known (p : Plan A L) (s : Packet X R) : Prop := ∀ a ∈ s.data, D.seen p a

def read (R : Z → Z → Prop) (b : Finset (X × Bool)) : Gate F (Packet X R) where
  fit p s := s.pins ⊆ b ∧ D.Known p s
  down l f := ⟨f.1,fun _ m => D.down l (f.2 _ m)⟩
  empty p := ⟨⊤,by simp [Packet.pins,Known,Packet.top_data]⟩

theorem joins (R : Z → Z → Prop) (b : Finset (X × Bool)) : Joins (D.read R b) := by
  intro p s t f g c
  refine ⟨s.join t c,s.join_left t c,s.join_right t c,?_,?_⟩
  · rw [Packet.join_pins]
    exact Finset.union_subset f.1 g.1
  exact fun a m => (Finset.mem_union.mp m).elim (f.2 a) (g.2 a)

end Record
end
end PaperII.HighSecond
