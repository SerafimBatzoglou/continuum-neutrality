import PaperII.ACodeBits
import PaperII.ACodeScan
/-! # ALM's first sentence, with a literal bounded matrix

Each key g and ladder table C is given universally by a set in H(ω₂).
The only constant in the language besides membership and equality is μ.
The existential block holds the three cuts, row and rank graphs, the
stream, scan certificates and arithmetic and presentation graphs.
-/
namespace Neutral.ACode
open Moore Moore.Syntax Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Continuum.FiniteHeight Continuum.Language Ordinal
noncomputable section

/-- A single bounded test for specified C and g in slots 5 and 7. -/
def reading : Test :=
  .and address (.and ScanSyntax.valid (.and Bits.checked Bits.presentations))

def Located (v : Env) (i : Address) : Prop :=
  (ω₁ < i.1.toOrd.val ∧ i.1.toOrd.val < i.2.1.toOrd.val ∧
    i.2.1.toOrd.val < i.2.2.toOrd.val) ∧
  Valid ((witness v).graphs i.2.2.toOrd.property) (tableOf (v 5))
    i.1.toOrd.val i.2.1.toOrd.val ∧
  Bits.Valid v ∧ Filled (keyOf (v 7)) (Bits.stream (v 14)) (v 19) (v 20)

theorem reading_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    reading.eval v ↔ ∃ i : Address, v 2 = atOrd i.2.2.toOrd.property ∧
      v 3 = atOrd i.1.toOrd.property ∧ v 4 = atOrd i.2.1.toOrd.property ∧ Located v i := by
  have cmp (i : Address) (vc : v 2 = atOrd i.2.2.toOrd.property)
      (va : v 3 = atOrd i.1.toOrd.property) (vb : v 4 = atOrd i.2.1.toOrd.property) :
      reading.eval v ↔ Located v i := by
    rw [reading,Test.eval,Test.eval,ScanSyntax.valid_ok _ _ _ v hm ho vc va vb,Test.eval,
      Bits.check_ok ho,Located]
    have ht : address.eval v ↔ ω₁ < i.1.toOrd.val ∧ i.1.toOrd.val < i.2.1.toOrd.val ∧
        i.2.1.toOrd.val < i.2.2.toOrd.val := by
      simp only [address,Test.eval,hm,vc,va,vb,atOrd,mu,ord_valid,true_and,mem_ord]
    rw [ht]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun h => Bits.presentations_ok hm ho h
  constructor
  · intro h
    have e : address.eval v := h.1
    simp only [address,Test.eval,ordinal_slot] at e
    obtain ⟨⟨c,hc⟩,⟨a,ha⟩,⟨b,hb⟩,_⟩ := e
    exact ⟨(a,b,c),hc,ha,hb,(cmp (a,b,c) hc ha hb).mp h⟩
  · rintro ⟨i,hc,ha,hb,h⟩
    exact (cmp i hc ha hb).mpr h

variable {C : Reading.LadderTable} {g : Key}

theorem reading_sound {v : Env} (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (hc : tableOf (v 5) = table C) (hg : keyOf (v 7) = g) (h : reading.eval v) :
    ∃ i f, codes C i f ∧ ∀ δ, ALM.presents (f δ) g δ := by
  obtain ⟨i,_,_,_,cuts,hv,_,hp⟩ := (reading_ok v hm ho).mp h
  rw [hc] at hv
  obtain ⟨F,_,hF⟩ := hv.reads cuts
  rw [Bits.data_eq] at hF
  rw [hg] at hp
  exact ⟨i,Bits.stream (v 14),⟨F,hF⟩,filled_iff.mp ⟨_,_,hp⟩⟩

abbrev U := Fin 2
abbrev E := Fin 22
abbrev Free := Unit ⊕ Option U ⊕ E

def slot (i : ℕ) : Free :=
  if i = 0 then .inl ()
  else if i = 1 then .inr (.inl none)
  else if i = 5 then .inr (.inl (some 0))
  else if i = 7 then .inr (.inl (some 1))
  else .inr (.inr ⟨i % 22,Nat.mod_lt _ (by decide)⟩)

def answers (i : Address) (r : Witness)
    (plus times pool rel idx : H) (k : E) : H :=
  match k.val with
  | 2 => Test.atOrd i.2.2.toOrd.property
  | 3 => Test.atOrd i.1.toOrd.property
  | 4 => Test.atOrd i.2.1.toOrd.property
  | 8 => r.node
  | 9 => r.rank
  | 10 => r.mu
  | 11 => r.first
  | 12 => r.second
  | 13 => r.last
  | 14 => r.bit
  | 15 => r.enum
  | 16 => r.scan
  | 17 => plus
  | 18 => times
  | 19 => pool
  | 20 => rel
  | 21 => idx
  | _ => mu

theorem reading_complete (u : Option U → H)
    (hc : tableOf (u (some 0)) = table C) (hg : keyOf (u (some 1)) = g)
    (h : ∃ i f, codes C i f ∧ ∀ δ, ALM.presents (f δ) g δ) :
    ∃ e : E → H, u none = zeroHeight 1 → reading.eval (env u e ∘ slot) := by
  obtain ⟨i,f,⟨F,hF⟩,hp⟩ := h
  obtain ⟨R,_,hd,hv⟩ := complete hF
  obtain ⟨r,rfl⟩ := graphs_onto i.2.2.toOrd.property R
  obtain ⟨pool,rel,ht⟩ := filled_iff.mpr hp
  obtain ⟨plus,times,idx,hp,hi⟩ := Bits.exists_valid
  let e := answers i r plus times pool rel idx
  let v := env u e ∘ slot
  refine ⟨e,fun ho => (reading_ok v rfl ho).mpr ⟨i,rfl,rfl,rfl,hF.cuts,?_,⟨hp,hi⟩,?_⟩⟩
  · rw [← hc] at hv
    exact hv
  · have he : Bits.stream (v 14) = f := (Bits.data_eq i.2.2.toOrd.property v).symm.trans hd
    rw [he,show keyOf (v 7) = g from hg]
    exact ht

def sentence : Sentence U E :=
  ⟨(Matrix.omega (.inr (.inl none))).imp ((guard.imp reading).compile slot)⟩

def a : Logic.Claim := ⟨sentence⟩

theorem eval (u : Option U → H) (e : E → H) :
    sentence.matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 → IsTable (tableOf (u (some 0))) →
        reading.eval (env u e ∘ slot)) := by
  unfold sentence
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff,Test.compile_ok,Test.eval]
  apply forall_congr'
  intro h
  rw [guard_ok _ rfl h]
  rfl

def inputs (t z : H) : Option U → H :=
  Matrix.add (fun i => if i = 0 then t else z) (zeroHeight 1)

theorem a_iff : a.TrueIn ↔ ∀ C, GoodLadder C → ∀ g : Key, ∃ i f,
    codes C i f ∧ ∀ δ, ALM.presents (f δ) g δ := by
  change Holds sentence ↔ _
  constructor
  · intro h C good g
    obtain ⟨t,ht⟩ := table_onto (table C)
    obtain ⟨z,hz⟩ := key_onto g
    obtain ⟨e,he⟩ := h (inputs t z)
    have ok : IsTable (tableOf t) := ht.symm ▸ good_iff.mpr good
    exact reading_sound (v := env (inputs t z) e ∘ slot) rfl rfl ht hz
      ((eval _ _).mp he rfl ok)
  intro h u
  by_cases ok : IsTable (tableOf (u (some 0)))
  · obtain ⟨C,hg,hc⟩ := ok.realize
    obtain ⟨e,he⟩ := reading_complete u hc.symm rfl (h C hg (keyOf (u (some 1))))
    exact ⟨e,(eval u e).mpr (fun ho _ => he ho)⟩
  exact ⟨fun _ => mu,(eval _ _).mpr (fun _ x => (ok x).elim)⟩

theorem psiOne : a.TrueIn → ∀ C, GoodLadder C → ∀ g : Key, ∃ i f,
    codes C i f ∧ ∀ δ, AtLimit δ → ALM.presents (f δ) g δ := by
  intro h C good g
  obtain ⟨i,f,hi,hf⟩ := a_iff.mp h C good g
  exact ⟨i,f,hi,fun δ _ => hf δ⟩

end
end Neutral.ACode
