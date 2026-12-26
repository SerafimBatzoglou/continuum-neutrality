import Neutral.URead
/-! The generic writer at a scheduled list stage. We allow subsequent
forcing through any projection to the full two-step presentation. -/
namespace Neutral.UBool
open Moore Moore.PsiBool Moore.Reading ListStep ListStep.Prefix Ordinal
open Continuum (Value Projection)
open Continuum.BooleanTest (pull)
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R] {N : Input P}
  {p q : R} {M : Input R} {i : I}

def baseMap (N : Input P) : Projection (Full N) P where
  proj := Full.base
  mono _ _ l := l.1
  lift x p l := by
    obtain ⟨q,k,s,v⟩ := (Continuum.Value.some_at ..).mp x.total p l
    exact ⟨_,belowName x q (k.trans l) s v,k⟩

def factor (π : Projection R (Full N)) : Projection R P where
  proj p := (π.proj p).base
  mono _ _ l := (π.mono l).1
  lift p s k := by
    obtain ⟨x,a,b⟩ := (baseMap N).lift (π.proj p) s k
    obtain ⟨q,l,t⟩ := π.lift p x a
    exact ⟨q,l,t.1.trans b⟩

def ExtendsInput (π : Projection R P) (M : Input R) (N : Input P) :=
  (∀ a, M.C a = pull π (N.C a)) ∧ ∀ d k, M.X d k = pull π (N.X d k)

theorem transfer_row {π : Projection R P} (e : ExtendsInput π M N)
    {δ : I} {y : Row δ} (a : N.fixes (π.proj p) y) : M.fixes p y := by
  refine ⟨fun n => ?_,fun n => ?_⟩
  · rw [e.1]
    exact a.1 n
  rw [e.2]
  have g := a.2 n
  split
  · next h => rw [ite_eq_left h] at g; exact g
  · next h =>
    rw [ite_eq_right h] at g
    exact fun q l v => g _ (π.mono l) v

variable (π : Projection R (Full N))

def picks (i : I) (p : R) (s : Piece) :=
  ∃ a : Pair N, π.proj p ≤ pack a ∧ i < a.data.top ∧ a.data.words i = s

theorem picks_of (l : q ≤ p) {s} (h : picks π i p s) : picks π i q s :=
  let ⟨a,t,b,c⟩ := h
  ⟨a,(π.mono l).trans t,b,c⟩

theorem high (tot : Total P) (p : R) (i : I) :
    ∃ a : Pair N, pack a ≤ π.proj p ∧ i < a.data.top := by
  obtain ⟨x,h⟩ := reduce (π.proj p)
  obtain ⟨q,k,t,b,e,v⟩ := length N tot x.yes (max x.data.top (Tower.next i)) (le_max_left ..)
  exact ⟨⟨q,t,v⟩,(pack_le.mpr (show (⟨q,t,v⟩ : Pair N) ≤ x from ⟨k,b⟩)).trans h,
    (Tower.next_high i).trans_le ((le_max_right ..).trans_eq e.symm)⟩

def writer (tot : Total P) : WriterName R := fun i =>
  { pick := picks π i
    down := fun l h => picks_of π l h
    one := by
      rintro p _ _ ⟨a,b,c,rfl⟩ ⟨x,y,z,rfl⟩
      obtain ⟨t,h⟩ := reduce (π.proj p)
      exact ((pack_le.mp (h.trans b)).2.2 i c).symm.trans
        ((pack_le.mp (h.trans y)).2.2 i z)
    full := by
      intro p
      obtain ⟨x,l,h⟩ := high π tot p i
      obtain ⟨q,k,b⟩ := π.lift p _ l
      exact ⟨q,k,_,x,b,h,rfl⟩ }

theorem serves (tot : Total P) (e : ExtendsInput (factor π) M N) : Serves M := by
  refine ⟨writer π tot,fun δ m p => ?_⟩
  obtain ⟨a,l,t⟩ := high π tot p δ
  obtain ⟨u,b,y,v⟩ := N.decide tot m a.base
  let x : Pair N := ⟨u,a.data,Prefix.lower N a.yes b⟩
  have le : x ≤ a := ⟨b,le_rfl⟩
  obtain ⟨q,k,w⟩ := π.lift p (pack x) ((pack_le.mpr le).trans l)
  have g : N.fixes ((factor π).proj q) y := N.down w.1 v
  obtain ⟨z,h⟩ := a.yes _ t.le m _ b y v
  exact ⟨q,k,z,y,a.data.words,transfer_row e g,
    fun n => ⟨x,w,(y.1.low n).trans t,rfl⟩,h⟩
end
end Neutral.UBool
