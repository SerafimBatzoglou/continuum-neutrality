import Moore.RelativeJoin

/-!
A direct relation bound for the mixed block with fresh auxiliary
factors. The word at a coordinate need only be decided where it is
used by a finite label.
-/
namespace Moore.Relative
open Set Branches Mixed Mixed.Block
open Continuum (Compatible)
open scoped Classical
noncomputable section

variable {Q P I L V Idx : Type} [Preorder Q] [Preorder P] {T : Template}
  {D : Plan T Idx} {vote : Q → Idx × ℕ → Bool → Prop}

structure Votes (vote : Q → Idx × ℕ → Bool → Prop) : Prop where
  down : ∀ {p q k d}, p ≤ q → vote q k d → vote p k d
  single : ∀ {p k d e}, vote p k d → vote p k e → d = e

theorem Votes.lower (h : Votes vote) {p q : Q} {a : Raw Idx V} {path : Idx → Branch T.tree}
    (le : p ≤ q) (ha : Check path (vote q) a) : Check path (vote p) a :=
  ⟨fun x m => ⟨(ha.branch x m).1,h.down le (ha.branch x m).2⟩,ha.unique,
    fun x m => ⟨(ha.color x m).1,h.down le (ha.color x m).2⟩,ha.safe⟩

omit [Preorder Q] in
theorem at_site {a : Raw Idx V} {q : Q} {path : Idx → Branch T.tree}
    (ok : Check path (vote q) a) {k} (m : k ∈ sites a) : ∃ d, vote q k d := by
  rcases Finset.mem_union.mp m with h|h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,(ok.branch x hx).2⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  exact ⟨_,(ok.color x hx).2⟩

structure Static (Q P : Type) [Preorder Q] [Preorder P] (D : Plan T Idx) : Prop where
  cover : Cover Q
  joint : Joint Q P D
  roots : ∀ i n d, Nonempty ↥(T.along (D.path i) n d)
  split : ∀ i n d, Split (D.sides i n d).tree

abbrev Label (Idx V P : Type) := Raw Idx V × P

def Hit (D : Plan T Idx) (vote : Q → Idx × ℕ → Bool → Prop)
    (p q : Q) (a b : Label Idx V P) :=
  ∃ s ≤ p, s ≤ q ∧ ∃ z : Label Idx V P,
    Check D.path (vote s) z.1 ∧ value D.path z.1 ≤ value D.path a.1 ∧
    value D.path z.1 ≤ value D.path b.1 ∧ z.2 ≤ a.2 ∧ z.2 ≤ b.2

theorem Static.pair (h : Static Q P D) (v : Votes vote)
    (q : I → Q) (l : I → L) (a : I → Label Idx V P)
    (ok : ∀ i, Check D.path (vote (q i)) (a i).1) {b} (big : Big q l b) :
    ∃ i j, l i ≠ l j ∧ Hit D vote (q i) (q j) (a i) (a j) := by
  obtain ⟨J,f,u,s,r,le,g,_,root,dis⟩ := delta h.cover (fun i => sites (a i).1) big
  choose d hd using fun i : J => fun k : r => at_site (ok (f i)) (root i k.property)
  obtain ⟨w,t,_,large⟩ := h.cover.thin d g
  let K := {i | d i = w}
  let words : Idx → Word := fun i n => if h : (i,n) ∈ r then w ⟨(i,n),h⟩ else false
  let B := changeWords D words
  have seen (i : K) (k) (m : k ∈ r) : vote (q (f i)) k (bit B k) := by
    have e : d i = w := i.property
    have c := hd i ⟨k,m⟩
    rw [e] at c
    have eq : bit B k = w ⟨k,m⟩ := by simp [bit,B,changeWords,words,m]
    rw [eq]
    exact c
  have roots : Roots B := fun k => h.roots _ _ _
  choose z c cap using fun i : K => capture (D := B) (r := r) (ok (f i)) roots
    (fun k m _ vote => v.single vote (seen i k m))
  let piece := fun i : K => ((((a (f i)).2,z i),c i),(a (f i)).1.bits)
  have cc : RCC Q (Piece B r P V) := joint_piece B r h.joint h.cover (fun _ => h.split _ _ _)
  obtain ⟨i,j,ne,⟨y,yi,yj⟩,⟨p,pi,pj⟩⟩ := cc _ _ piece large
  have down := yi.trans (le i)
  have down' := yj.trans (le j)
  have diff : i.val ≠ j.val := fun e => ne (congrArg (l ∘ f) e)
  obtain ⟨x,hx,xi,xj⟩ := merge (D := B) (v.lower down (ok _)) (v.lower down' (ok _))
    (cap i) (cap j) (fun k m => v.down down (seen i k m)) (dis _ _ diff ⟨y,yi,yj⟩)
    ⟨p.1.1.2,pi.1.1.2,pj.1.1.2⟩ ⟨p.1.2,pi.1.2,pj.1.2⟩ ⟨p.2,pi.2,pj.2⟩
  exact ⟨f i,f j,ne,y,down,down',(x,p.1.1.1),hx,xi,xj,pi.1.1.1,pj.1.1.1⟩

structure Antichain (D : Plan T Idx) (vote : Q → Idx × ℕ → Bool → Prop)
    (R : Set (Q × Label Idx V P)) : Prop where
  check : ∀ p a, (p,a) ∈ R → Check D.path (vote p) a.1
  anti : ∀ p a, (p,a) ∈ R → ∀ q b, (q,b) ∈ R → Hit D vote p q a b → a = b

def possible (R : Set (Q × Label Idx V P)) (p : Q) :=
  {a | ∃ q, (q,a) ∈ R ∧ Compatible p q}

theorem Static.bound (h : Static Q P D) (v : Votes vote)
    (R : Set (Q × Label Idx V P)) (ant : Antichain D vote R) (p : Q) :
    ∃ q ≤ p, (possible R q).Countable := by
  by_contra! no
  let q := fun i : R => i.val.1
  let a := fun i : R => i.val.2
  have big : Big q a p := by
    intro s sp cnt
    apply no s sp (cnt.mono ?_)
    rintro x ⟨t,tx,c⟩
    exact ⟨⟨(t,x),tx⟩,c,rfl⟩
  obtain ⟨i,j,ne,yes⟩ := h.pair v q a a (fun i => ant.check _ _ i.property) big
  exact ne (ant.anti _ _ i.property _ _ j.property yes)

end
end Moore.Relative
