import Moore.ForcedStarts

/-!
# Ground upper bounds on game replies

The third bound depends on the state and third request alone. The
cofinality hypotheses allow taking a bound over all previous same-round
requests and all previous same-round replies. Both earlier bounds have
the corresponding property.
-/
namespace Moore.Game.Forced
open Reading Cardinal Set Continuum
noncomputable section
variable {Q A B C : Type} [Preorder Q] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {κ : Cardinal.{0}}

theorem cap (cc : ChainCondition κ Q) (small : κ ≤ Order.cof A)
    (R : A → A → A → Q → Prop) (a : A)
    (d : ∀ x e u v, v ≤ u → R a x e u → R a x e v) :
    ∃ b, ∀ u, Move R a u → ∃ v ≤ u, ∃ x e, a ≤ x ∧ x < e ∧ e ≤ b ∧ R a x e v := by
  let D := {u : Q | ∃ x e, a ≤ x ∧ x < e ∧ R a x e u}
  obtain ⟨s,sub,anti,mx⟩ := Continuum.antichain D
  choose x e ax xe h using fun t : s =>
    show ∃ x e, a ≤ x ∧ x < e ∧ R a x e t.val from sub t.property
  obtain ⟨b,hb⟩ := strict_bound ((Moore.Iteration.antichain_small cc anti).trans_le small) e
  refine ⟨b,?_⟩
  intro u m
  obtain ⟨r,ru,hr⟩ := m u le_rfl
  obtain ⟨v,hv,t,tr,tv⟩ := mx r hr
  let j : s := ⟨v,hv⟩
  exact ⟨t,tr.trans ru,x j,e j,ax j,xe j,(hb j).le,d _ _ _ _ tv (h j)⟩

theorem compress {D E : Type} [LinearOrder E] (h : #D < Order.cof E)
    {R : D → E → Prop} (mono : ∀ i {x y}, x ≤ y → R i x → R i y)
    (ex : ∀ i, ∃ x, R i x) : ∃ y, ∀ i, R i y := by
  choose f hf using ex
  obtain ⟨y,hy⟩ := strict_bound h f
  exact ⟨y,fun i => mono i (hy i).le (hf i)⟩

structure Limits (A B C : Type) where
  a : Position A B C → A → A
  b : Position A B C → B → B
  c : Position A B C → C → C

def Limits.bound (L : Limits A B C) (s : Position A B C) (l : Triple A B C) :
    Triple A B C := (L.a s l.1,L.b s l.2.1,L.c s l.2.2)

variable (P : I → Position A B C → Q → Prop)

def Respond (L : Limits A B C) (ν : I) (n : ℕ) (s : Position A B C)
    (l p e : Triple A B C) (q : Q) : Prop :=
  l ≤ p ∧ Below p e ∧ e ≤ L.bound s l ∧ win (P ν) (play s l p e) n q

def Bounded (L : Limits A B C) : Prop :=
  ∀ ν n s l u, win (P ν) s (n+1) u → ∃ v ≤ u, ∃ p e, Respond P L ν n s l p e v

theorem uniform {J E : Type} [LinearOrder E] (h : #J < Order.cof E)
    (cc : ChainCondition κ Q) (small : κ ≤ Order.cof E)
    (R : J → E → E → E → Q → Prop) (a : E)
    (d : ∀ j x e u v, v ≤ u → R j a x e u → R j a x e v) :
    ∃ b, ∀ j u, Move (R j) a u → ∃ v ≤ u, ∃ x e, a ≤ x ∧ x < e ∧ e ≤ b ∧ R j a x e v := by
  apply compress h _ (fun j => cap cc small (R j) a (d j))
  intro i c b le H u hu
  obtain ⟨v,uv,x,e,ax,xe,ec,t⟩ := H u hu
  exact ⟨v,uv,x,e,ax,xe,ec.trans le,t⟩

omit [LinearOrder A] in
theorem indices {D : Type} {m : Cardinal.{0}} (inf : ℵ₀ ≤ m)
    (h : #D ≤ m) (hA : #A ≤ m) : #(D × A × A × A) ≤ m := by
  simp only [mk_prod,Cardinal.lift_id]
  exact mul_le_of_le inf h (mul_le_of_le inf hA (mul_le_of_le inf hA hA))

theorem limits (K : Sizes A B C) (cc : ChainCondition κ Q) (sm : κ ≤ Order.cof A)
    (d : ∀ ν, PayDown (P ν)) : ∃ L, Bounded P L := by
  let R (s : Position A B C) (ν : I) (n : ℕ) (a p e : A) (b x f : B) (c y g : C) :=
    win (P ν) (play s (a,b,c) (p,x,y) (e,f,g)) n
  let T (s : Position A B C) (ν : I) (n : ℕ) (a p e : A) (b x f : B) (v : Q) :=
    ∀ c, Move (R s ν n a p e b x f) c v
  let U (s : Position A B C) (ν : I) (n : ℕ) (a p e : A) (u : Q) := ∀ b, Move (T s ν n a p e) b u
  have smB := sm.trans ((cof_bound A).trans K.b.le)
  have smC := smB.trans ((cof_bound B).trans K.c.le)
  have high := (aleph0_lt_aleph_one.trans K.a).le.trans (cof_bound A)
  have highB := high.trans (K.b.le.trans (cof_bound B))
  have ja := large_pairs K.a
  have jb := indices high (ja.le.trans (cof_bound A)) (le_refl #A)
  have jc := indices highB (jb.trans (K.b.le.trans (cof_bound B))) (le_refl #B)
  choose a ha using fun s l => uniform ja cc sm (fun j => U s j.1 j.2) l
    (fun _ _ _ _ _ le t b => (t b).down le)
  choose b hb using fun s l => uniform (jb.trans_lt K.b) cc smB
    (fun j => T s j.1.1 j.1.2 j.2.1 j.2.2.1 j.2.2.2) l
    (fun _ _ _ _ _ le t c => (t c).down le)
  choose c hc using fun s l => uniform (jc.trans_lt K.c) cc smC
    (fun j => R s j.1.1.1 j.1.1.2 j.1.2.1 j.1.2.2.1 j.1.2.2.2 j.2.1 j.2.2.1 j.2.2.2)
    l (fun j _ _ _ _ le t => down (d j.1.1.1) t le)
  refine ⟨⟨a,b,c⟩,?_⟩
  rintro ν n s ⟨i,j,k⟩ u h
  obtain ⟨v,vu,p,e,ip,pe,ea,hv⟩ := ha s i (ν,n) u (h i)
  obtain ⟨t,tv,x,f,jx,xf,fb,ht⟩ := hb s j ((ν,n),i,p,e) v (hv j)
  obtain ⟨w,wt,y,g,ky,yg,gc,hw⟩ := hc s k (((ν,n),i,p,e),j,x,f) t (ht k)
  exact ⟨w,wt.trans (tv.trans vu),(p,x,y),(e,f,g),⟨ip,jx,ky⟩,⟨pe,xf,yg⟩,⟨ea,fb,gc⟩,hw⟩

end
end Moore.Game.Forced
