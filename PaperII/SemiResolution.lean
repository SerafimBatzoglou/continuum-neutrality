import PaperII.SemiNames

/-! # Simultaneous resolution in a countable outer model -/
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

abbrev TotalAt (W : Run L) (A : Set (Stage θ)) :=
  @Neutral.ListStep.Prefix.Total _ (W.order A)

theorem fixed_below (a : Lower A) (tot : TotalAt W A)
    (cnt : (groups U).Countable) (h : ordinary W U A r) :
    ∃ t, Le W A t r ∧ Fixed W U A t := by
  let G := {E ∈ groups U | Dense W A E}
  have : Countable G := (cnt.mono (show G ⊆ groups U from fun _ k => k.1)).to_subtype
  let _ := W.order A
  let E (g : G) := {p : Plan L A | (¬ ∃ y, Le W A y p.send ∧ Le W A y r) ∨
    ∃ y ∈ plans U, y ∈ g.val ∧ Le W A p.send y}
  have den (g : G) : Neutral.ListStep.Prefix.Dense (E g) := by
    intro p
    by_cases l : ∃ y, Le W A y p.send ∧ Le W A y r
    · obtain ⟨y,m,v⟩ := l
      obtain ⟨z,n,d,q,s,b⟩ := h _ g.property.1 g.property.2 y v
      have u := (restrict_iff a).mpr (s.trans m)
      rw [restrict_send] at u
      exact ⟨_,u,.inr ⟨z,n,d,(restrict_iff a).mp (by rw [restrict_send]; exact (restrict_iff a).mpr b)⟩⟩
    exact ⟨p,le_rfl,.inl l⟩
  obtain ⟨t,l,x⟩ := Neutral.ListStep.Prefix.together tot E den (restrictPlan A r)
  have lt : Le W A t.send r := (restrict_iff a).mp (by rwa [restrict_send])
  refine ⟨t.send,lt,?_⟩
  intro e g d
  obtain ⟨p,k,o⟩ := x ⟨e,g,d⟩
  have b : Le W A t.send p.send := (restrict_iff a).mp (by rwa [restrict_send,restrict_send])
  obtain ⟨y,z,m,v⟩ := k.resolve_left (fun n => n ⟨_,b,lt⟩)
  exact ⟨y,z,m,b.trans v⟩

def Reply (W : Run L) (A : Set (Stage θ)) (g : Label W A)
    (r : Whole L) (x : Cell L) :=
  Stable W A g.val r ∧
    ∀ E, g.val r = many E → Dense W A E → ∃ y ∈ E, x = plan y ∧ Le W A r y

theorem reply (g : Label W A) (p : Whole L) :
    ∃ t, Le W A t p ∧ ∃ x, Reply W A g t x := by
  obtain ⟨r,h,l⟩ := g.property p
  by_cases k : ∃ E, g.val r = many E ∧ Dense W A E
  · obtain ⟨E,u,d⟩ := k
    obtain ⟨y,m,b⟩ := d r
    refine ⟨y,b.trans l,plan y,Stable.down h b,?_⟩
    intro F e _
    obtain rfl := mi (e.symm.trans ((h _ b).trans u))
    exact ⟨y,m,rfl,Le.self _ _ _⟩
  exact ⟨r,l,plan r,h,fun E e d => (k ⟨E,e,d⟩).elim⟩

theorem responder (g : Label W A) :
    ∃ f : Label W A, Dense W A {p | Stable W A f.val p ∧ Reply W A g p (f.val p)} := by
  let _ := order W A
  obtain ⟨S,sub,anti,maxi⟩ := antichain {t | ∃ x, Reply W A g t x}
  choose v hv using (show ∀ t : S, ∃ x, Reply W A g t.val x from fun t => sub t.property)
  let f (p : Whole L) := if h : ∃ t : S, p ≤ t.val then v h.choose else plan p
  have same (p) (t : S) (s : p ≤ t.val) : f p = v t := by
    have h : ∃ t : S, p ≤ t.val := ⟨t,s⟩
    rw [show f p = v h.choose from dite_eq_left h]
    exact congrArg v (Subtype.ext (Classical.byContradiction fun ne =>
      anti h.choose.property t.property ne ⟨p,h.choose_spec,s⟩))
  have good : Dense W A {p | Stable W A f p ∧ Reply W A g p (f p)} := by
    intro p
    obtain ⟨t,w,x,y⟩ := reply g p
    obtain ⟨u,k,q,l,b⟩ := maxi _ ⟨x,y⟩
    let z : S := ⟨u,k⟩
    have e := same q z b
    have a := hv z
    refine ⟨q,⟨fun s h => (same s z (Le.trans h b)).trans e.symm,Stable.down a.1 b,?_⟩,Le.trans l w⟩
    intro E eq d
    obtain ⟨j,o,c,h⟩ := a.2 E ((a.1 _ b).symm.trans eq) d
    exact ⟨j,o,e.trans c,Le.trans b h⟩
  refine ⟨⟨f,?_⟩,good⟩
  intro p
  obtain ⟨t,y,w⟩ := good p
  exact ⟨t,y.1,w⟩

namespace Codes
variable (c : Codes L)

theorem resolve (W : Run L) (A) :
    Often fun m => ∀ U r, m ⊆ U → Fixed W U A r → Fixed W (c.expand W A r m) A r := by
  choose f hf using (fun g : Label W A => responder g)
  have o := visit (c.inj W A) fun g => (Often.include_one (c.tag W A (f g))).and
    (Often.include_one (many (L := L) {p | Stable W A (f g).val p ∧ Reply W A g p ((f g).val p)}))
  refine o.mono ?_
  intro m h U r sub l E y d
  obtain ⟨g,j,e⟩ := y
  obtain ⟨t,_,⟨k,u⟩,b⟩ := l _ (sub (h g j).2) (hf g)
  obtain ⟨v,w,z,p⟩ := u.2 _ ((u.1 _ b).symm.trans e) d
  exact ⟨v,⟨_,(h g j).1,(k _ b).trans z⟩,w,b.trans p⟩

theorem retain (W : Run L) (A) :
    Often fun m => ∀ r, Fixed W m A r → c.expand W A r m ⊆ m := by
  have o := visit (c.inj W A) fun g =>
    (Often.include_one (many (L := L) {p | Stable W A g.val p})).and
      (visit (pi (L := L)) fun p => Often.include_one (g.val p))
  refine o.mono ?_
  rintro m h r l _ ⟨g,k,rfl⟩
  obtain ⟨t,p,w,v⟩ := l _ (h g k).1 g.property
  change g.val r ∈ m
  rw [w r v]
  exact (h g k).2 t p

theorem ticket_label (W : Run L) (A) (a : Lower A) (tot : TotalAt W A)
    (s : Panel (Cell L)) :
    ∃ g : Label W A, ∀ r, ∀ h : SmallFamily (c.expand W A r '' s.val),
      g.val r = c.ticket ⟨c.expand W A r '' s.val,h⟩ := by
  have sm (r) : SmallFamily (c.expand W A r '' s.val) := by
    refine ⟨s.property.1.image _,?_⟩
    rintro _ ⟨m,j,rfl⟩
    exact c.small _ _ _ (s.property.2 m j)
  let f := fun r => c.ticket ⟨_,sm r⟩
  refine ⟨⟨f,?_⟩,fun _ _ => rfl⟩
  intro p
  obtain ⟨t,y,l⟩ := c.settle a tot (s.property.1.sUnion s.property.2) p
  refine ⟨t,?_,l⟩
  intro u k
  apply congrArg c.ticket
  apply Subtype.ext
  apply image_congr
  intro m e
  exact c.stays (fun g x => y g (mem_sUnion_of_mem x e)) k

theorem ticket_rule (W : Run L) (A) (a : Lower A) (tot : TotalAt W A) :
    Often fun m => ∀ s, c.records s m →
      ∀ r, c.records (c.expand W A r '' s) (c.expand W A r m) := by
  choose f hf using c.ticket_label W A a tot
  refine (visit c.ticket.injective (fun s => Often.include_one (c.tag W A (f s)))).mono ?_
  rintro m v s ⟨sm,b⟩ r
  refine ⟨⟨sm.1.image _,?_⟩,fun t => ⟨f ⟨s,sm⟩,v _ (b sm),hf _ r t⟩⟩
  rintro _ ⟨x,e,rfl⟩
  exact c.small _ _ _ (sm.2 x e)

end Codes

end Outer

end
end PaperII.Towers
