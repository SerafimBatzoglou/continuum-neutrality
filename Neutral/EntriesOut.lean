import Moore.PhiBoolean
import Moore.PhiEvaluation
/-! The bounded output does not test that the branch list exhausts
the paths. This is the proof from Moore.PhiTree.Boolean with just
Entries in place of Complete. -/
namespace Neutral.WeakTree
open Moore Moore.Branches Moore.PhiTree Moore.PhiTree.Boolean
open Moore.Syntax (Q number finite_val firstLimit)
open Continuum (Value CCC Index)
open Continuum.Value (all_at some_at inf_at imp_at)
noncomputable section
variable {P : Type} [Preorder P] {R H : Graph P} {p : P}
variable {W : Listing P} {A : P → Node → ℕ → Prop}

theorem listed_at (w : Entries (input R H) W) {i j x : Level} (u : W i p (j,x)) :
    (listed W i x).atCond p :=
  fun q l => ⟨q,le_rfl,j,(w.entry i p _ u).down le_rfl l u⟩

theorem removed_at (w : Entries (input R H) W) {x i j : Level}
    (m : (H x j).atCond p) (h : i < j) (u : W i p (j,x)) :
    (removed H (listed W) x).atCond p := by
  apply (some_at ..).mpr
  intro q l
  refine ⟨q,le_rfl,i,(some_at ..).mpr ?_⟩
  intro s k
  exact ⟨s,le_rfl,j,(H x j).down (k.trans l) m,h,
    (listed W i x).down (k.trans l) (listed_at w u)⟩

theorem survives_of_no_removal (w : Entries (input R H) W) {x j : Level}
    (b : Live (input R H) p (j,x)) (no : ∀ q ≤ p, ¬(removed H (listed W) x).atCond q) :
    Survives (input R H) W p (j,x) := by
  refine ⟨b,?_⟩
  intro i h q l u
  exact no _ l (removed_at w ((live_iff _).mp (b.down l)).2.2 h u)

theorem weaker_separates (w : Entries (input R H) W) (c : Coloring (input R H) W A)
    {x y i j : Level} {k : ℕ} (r : Rel (input R H) p (i,x) (j,y))
    (u : A p (i,x) k) (v : A p (j,y) k) :
    (Value.const P (x = y) ⊔ (removed H (listed W) x ⊔ removed H (listed W) y)).atCond p := by
  intro q l
  by_cases m : ∃ s ≤ q, (removed H (listed W) x).atCond s ∨ (removed H (listed W) y).atCond s
  · obtain ⟨s,t,h⟩ := m
    exact ⟨s,t,.inr fun b f => ⟨b,le_rfl,h.imp (Value.down _ f) (Value.down _ f)⟩⟩
  · obtain ⟨a,b⟩ := (tree R H).dom (r.down l)
    have g := survives_of_no_removal w a (fun s t h => m ⟨s,t,.inl h⟩)
    have f := survives_of_no_removal w b (fun s t h => m ⟨s,t,.inr h⟩)
    exact ⟨q,le_rfl,.inl (congrArg Prod.snd (c.separates g f (r.down l)
      (c.down l u) (c.down l v)))⟩

theorem output_of_entries (w : Entries (input R H) W) (c : Coloring (input R H) W A) :
    valid R H ≤ output R H (listed W) (painted H A) := by
  intro p h
  simp only [output,inf_at,all_at,imp_at,some_at]
  refine ⟨?_,?_,?_,?_⟩
  · intro i x y q _ m r k n s t
    obtain ⟨a,e,j,l⟩ := m s (t.trans k)
    obtain ⟨b,f,j',l'⟩ := n a (e.trans t)
    have d := w.entry i a _ l
    have u := d.down le_rfl f l
    refine ⟨b,f.trans e,?_⟩
    rcases le_total j j' with v|v
    · exact .inl ((rel_iff _ _).mp (d.chain f u l' v)).2.1
    · exact .inr ((rel_iff _ _).mp (d.chain f l' u v)).2.1
  · intro i x j q _ m r k
    obtain ⟨a,e,z,l⟩ := m r k
    have d := w.entry i a _ l
    obtain ⟨b,f,⟨t,y⟩,eq,u⟩ := d.dense a le_rfl j
    change t = j at eq
    subst t
    exact ⟨b,f.trans e,y,listed_at w u,((live_iff _).mp (d.live f u)).2.2⟩
  · intro x q l m r k
    obtain ⟨a,e,j,d⟩ := (facts ((valid R H).down (k.trans l) h)).full x ((R _ _).down k m)
    obtain ⟨b,f,n,v⟩ := c.dense a (j,x)
    exact ⟨b,f.trans e,number n,(finite_val _).mpr ⟨_,rfl⟩,painted_at c ((H _ _).down f d) v⟩
  · intro x y n q l r a e u b f v
    apply Value.regular
    intro z t
    obtain ⟨s,k,i,m,hx,hm,cm⟩ := u z (t.trans f)
    obtain ⟨w',k',j,m',hy,hn,cn⟩ := v s (k.trans t)
    have eq := inject_number (hm.trans hn.symm)
    subst m'
    have tq := k'.trans (k.trans (t.trans (f.trans e)))
    exact ⟨w',k'.trans k,weaker_separates w c ((rel_iff _ _).mpr
      ⟨(valid R H).down (tq.trans l) h,(R _ _).down tq r,(H _ _).down k' hx,hy⟩)
      (c.down k' cm) cn⟩
def Certified (P : Type) [Preorder P] :=
  ∀ T : Input P, TreeLaw T → ∃ W A, Entries T W ∧ Coloring T W A

theorem literal [Nonempty P] (cc : CCC P) (h : Certified P) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.phi) = ⊤ := by
  apply closed_top cc
  apply close_top cc Syntax.Lists.body
  intro v
  obtain ⟨W,A,w,c⟩ := h _ (tree (v 0) (v 1))
  refine ⟨fun i => if i = 0 then listed W else painted (v 1) A,?_⟩
  rw [Syntax.Lists.body,eval,valid_eq,output_eq]
  apply top_unique
  exact fun p _ => (imp_at ..).mpr (fun q _ => output_of_entries w c q)

end
end Neutral.WeakTree
