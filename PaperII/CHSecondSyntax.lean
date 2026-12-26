import PaperII.CHSecondCompiler
import Neutral.Widths

/-! # Boolean form of the diagram requirements -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

namespace Check
open DBool (cell along lengths)
def writing (X : Data P) (d : O) :=
  (exO ω fun m => along X d m (fun i l => allO ω fun k =>
      implies (less k l) (agree (cell X 21 i k) (cell X 22 d k)))) ⊓
   (allO ω fun k => exO ω fun m => along X d m (fun _ l => less k l))

def named (X : Data P) (c d n y : O) :=
  allO c fun t => implies (X 24 [d,n,t]) (same t y)

def constants (X : Data P) (a b c d : O) :=
  exO ω fun i => natZero i ⊓ exO ω fun j => natNext i j ⊓ exO ω fun k =>
    natNext j k ⊓ (named X c d i ω₁ ⊓ (named X c d j a ⊓ named X c d k b))

def query (X : Data P) (d i n : O) :=
  exO ω fun z => pairing X i n z ⊓ cell X 22 d z

def evenBit (X : Data P) (d i n : O) :=
  exO ω fun k => X 17 [n,n,k] ⊓ query X d i k

def oddBit (X : Data P) (d i n : O) :=
  exO ω fun k => X 17 [n,n,k] ⊓ exO ω fun l => natNext k l ⊓ query X d i l

def orderBits (X : Data P) (c d : O) :=
  allO ω fun i => allO ω fun n => allO c fun x => allO c fun y =>
    implies (X 24 [d,i,x]) (implies (X 24 [d,n,y]) (agree (less x y) (evenBit X d i n)))

def memberBits (X : Data P) (c d : O) :=
  allO ω fun i => allO ω fun n => allO c fun x => allO ω₁ fun y =>
    implies (X 24 [d,i,x]) (implies (X 23 [d,n,y]) (agree (X 8 [y,x]) (oddBit X d i n)))

def numbers (X : Data P) (a b c d v : O) :=
  let totalJ := allO ω fun n => single ω₁ fun j => X 23 [d,n,j]
  let totalX := allO ω fun n => single c fun x => X 24 [d,n,x]
  let below := allO ω fun n => allO ω₁ fun j => implies (X 23 [d,n,j]) (less j v)
  let inc := allO ω fun i => allO ω fun n => implies (less i n) (allO ω₁ fun j => allO ω₁
    fun l => implies (X 23 [d,i,j]) (implies (X 23 [d,n,l]) (less j l)))
  let cof := allO ω₁ fun i => implies (less i v) (exO ω fun n => exO ω₁ fun j =>
    X 23 [d,n,j] ⊓ less i j)
  let covers := allO c fun x => implies (X 8 [v,x]) (exO ω fun n => X 24 [d,n,x])
  let inside := allO ω fun n => allO c fun x => implies (X 24 [d,n,x]) (X 8 [v,x])
  lim v ⊓ ((exO ω₁ fun j => X 10 [v,j] ⊓ less d j) ⊓
    (totalJ ⊓ (totalX ⊓ (below ⊓ (inc ⊓ (cof ⊓ (covers ⊓
      (inside ⊓ (constants X a b c d ⊓ (orderBits X c d ⊓ memberBits X c d))))))))))

def reply (X : Data P) (a b c : O) :=
  DBool.check X ⊓ (lengths X ⊓
    ((allO ω₁ fun d => implies (lim d) (writing X d)) ⊓
    (allO ω₁ fun d => implies (lim d) (exO ω₁ fun v => numbers X a b c d v))))

set_option maxHeartbeats 3000000 in
theorem reply_eq (X : Data P) (a b c : O) :
    eval X (values a b c) BCode.reply = reply X a b c := by rfl

end Check

/-- Output slots 17--22 are the same arithmetic and writing tables
as for U. Slots 23 and 24 record the diagram witnesses. -/
def join (X Y : Data P) : Data P := fun r => if r < 17 then X r else Y r

variable {A : Address}

abbrev Answers (P : Type) [Preorder P] (A : Address) := ∀ δ, Choice P (Diagram A δ)

def words (Z : Answers P A) (δ : I) : Choice P Word where
  pick p z := ∃ D, (Z δ).pick p D ∧ D.real = z
  down := by
    rintro _ _ _ l ⟨D,h,rfl⟩
    exact ⟨D,(Z δ).down l h,rfl⟩
  one := by
    rintro _ _ _ ⟨D,h,rfl⟩ ⟨E,k,rfl⟩
    exact congrArg Diagram.real ((Z δ).one h k)
  full p := by
    obtain ⟨q,l,D,h⟩ := (Z δ).full p
    exact ⟨q,l,D.real,D,h,rfl⟩

def output (f : UBool.WriterName P) (Z : Answers P A) : Data P := fun k u =>
  match k,u with
  | 23,[d,n,j] => (Z (lev d)).holds fun D => D.seq.seq (number n) = lev j
  | 24,[d,n,x] => (Z (lev d)).holds fun D => grd A.c (D.x (number n)) = x
  | _,_ => UBool.graphs f (words Z) k u

abbrev tables (X : Data P) (f : UBool.WriterName P) (Z : Answers P A) : Data P :=
  join X (output f Z)

variable {f : UBool.WriterName P} {Z : Answers P A} {D : Diagram A δ}

theorem index_at (h : (Z δ).pick p D) (n : ℕ) (j : I) :
    Local p (tables X f Z 23 [lv δ,n,lv j]) (D.seq.seq n = j) := by
  change Local p ((Z (lev (lv δ))).holds (fun V => V.seq.seq (number n) = lev (lv j))) _
  rw [lev_lv,lev_lv,number_nat]
  exact (Z δ).local_at h _

theorem point_at (h : (Z δ).pick p D) (n : ℕ) (x : A.c.ToType) :
    Local p (tables X f Z 24 [lv δ,n,grd A.c x]) (D.x n = x) := by
  change Local p ((Z (lev (lv δ))).holds fun V => grd A.c (V.x (number n)) = grd A.c x) _
  rw [lev_lv,number_nat]
  exact ((Z δ).local_at h _).cast ⟨fun e => ToType.mk.symm.injective (Subtype.ext e),
    congrArg (grd _)⟩

theorem arithmetic (p : P) : DBool.Calc p (tables X f Z) where
  add := (UBool.arithmetic (X := X) (f := f) (Z := words Z) p).add
  mul := (UBool.arithmetic (X := X) (f := f) (Z := words Z) p).mul

theorem total (p : P) : (DBool.lengths (tables X f Z)).atCond p :=
  UBool.total_at (X := X) (f := f) (Z := words Z) p

end Filter

end
end PaperII.CHSecond
