import Moore.PsiTree

/-!
# Fixed template, Boolean key and path readout

All four relations come from the canonical six-tuple packing. The main
path is fixed. For each bit, two genuinely Boolean names handle the
branch on the selected side and the coloring on the opposite side.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal Moore.Branches
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical

variable {P : Type} [Preorder P] {p : P}

def lev (x : O) : Level :=
  if h : x < ω₁ then ToType.mk ⟨x,h⟩ else ToType.mk ⟨0,omega_pos 1⟩

@[simp] theorem lev_lv (i : Level) : lev (lv i) = i := by
  rw [lev,dite_eq_left (lv_lt i)]
  exact ToType.mk.apply_symm_apply i

theorem lv_lev {x : O} (h : x < ω₁) : lv (lev x) = x := by
  rw [lev,dite_eq_left h]
  simp [lv,grd,ToType.toOrd]

def groundKey (P : Type) [Preorder P] (T : Template) : Word P :=
  fun x => Value.const P (lev x ∈ T.key)

def fixedHeight {D : Set Level} (T : Tree D) : Binary P :=
  fun x y => Value.const P (Ht T (lev x) (lev y))

theorem fixedHeight_at {D : Set Level} (T : Tree D) (x y : Level) (p : P) :
    (fixedHeight T (lv x) (lv y)).atCond p ↔ Ht T x y := by
  rw [fixedHeight,lev_lv,lev_lv]
  rfl

variable {T : Template} (B : Branch T.tree) (W : Grid P) (w : Data P)

abbrev templateData (T : Template) (W : Grid P) (w : Data P) :=
  data ⊥ W (unary (groundKey P T)) w

theorem packed_at (T : Template) (s t x y : Level) (n : ℕ) (d : Bool) (p : P) :
    let g := templateData T W w
    ((g 27 [lv s]).atCond p ↔ s ∈ T.domain) ∧
    ((g 28 [lv s,lv t]).atCond p ↔ T.rows (.order s t)) ∧
    ((g 29 [lv s,n,d.toNat,lv x]).atCond p ↔ x ∈ T.stored s n d) ∧
    ((g 30 [lv s,n,d.toNat,lv x,lv y]).atCond p ↔ x ≠ y ∧ T.edge s n d x y) := by
  obtain ⟨a,b,c,e⟩ := field_values ⊥ W (unary (groundKey P T)) w s t x y n d
  dsimp only [templateData,lv]
  rw [a,b,c,e]
  have key (i : Level) : unary (groundKey P T) [grd ω₁ i] =
      Value.const P (i ∈ T.key) := by
    change Value.const P (lev (lv i) ∈ T.key) = _
    rw [lev_lv]
  rw [key,key,key,key]
  exact ⟨Tuple.mem_pack T.rows (.domain s),Tuple.mem_pack T.rows (.order s t),
    Tuple.mem_pack T.rows (.stored s n d x),Tuple.mem_pack T.rows (.edge s n d x y)⟩

def mainRel (g : Data P) := restrict (fun x => g 27 [x]) (fun x y => g 28 [x,y])

theorem main_rel (T : Template) (i j : Level) (p : P) :
    (mainRel (templateData T W w) (lv i) (lv j)).atCond p ↔ Rel T.tree i j := by
  have dom (i : Level) (q : P) := (packed_at W w T i i i i 0 true q).1
  have edge (q : P) := (packed_at W w T i j i i 0 true q).2.1
  constructor
  · rintro ⟨hi,hj,c⟩
    refine ⟨(dom i p).mp hi,(dom j p).mp hj,?_⟩
    obtain ⟨q,_,e|e⟩ := c p le_rfl
    · obtain rfl := lv_inj e
      exact T.tree.refl _
    obtain ⟨x,y,rfl,rfl,_,u⟩ := (edge q).mp e
    exact u
  · rintro ⟨u,v,h⟩
    refine ⟨(dom i p).mpr u,(dom j p).mpr v,fun q _ => ⟨q,le_rfl,?_⟩⟩
    by_cases e : i = j
    · exact Or.inl (congrArg lv e)
    exact Or.inr ((edge q).mpr ⟨⟨i,u⟩,⟨j,v⟩,rfl,rfl,fun b => e (congrArg Subtype.val b),h⟩)

def fixedPath (B : Branch T.tree) (x : O) := Value.const P (lev x ∈ T.nodes B)

theorem fixedPath_at (x : Level) (p : P) :
    (fixedPath B (lv x)).atCond p ↔ x ∈ T.nodes B := by rw [fixedPath,lev_lv]; rfl

theorem main_path (p : P) : BranchLaw T.tree p (fixedPath B) := by
  constructor
  · intro q _ i j a b
    obtain ⟨x,rfl⟩ := (fixedPath_at B i q).mp a
    obtain ⟨y,rfl⟩ := (fixedPath_at B j q).mp b
    rcases le_total x y with u|u
    · exact Or.inl ⟨_,_,B.chain u⟩
    · exact Or.inr ⟨_,_,B.chain u⟩
  · intro q _ k
    exact ⟨q,le_rfl,B.node k,B.height k,(fixedPath_at _ _ _).mpr ⟨k,rfl⟩⟩

variable {W w}
def Tracks (B : Branch T.tree) (g : Data P) : Prop :=
  ∀ i : Level, g 22 [lv i] = fixedPath B (lv i)

theorem along_rel {n : ℕ} {d : Bool} (S : T.AlongTree B n d)
    (e : Tracks B (templateData T W w)) (i j : Level) (p : P) :
    (along (templateData T W w) n d.toNat (lv i) (lv j)).atCond p ↔ Rel S.tree i j := by
  let g := templateData T W w
  have path (s : Level) (q : P) : (g 22 [lv s]).atCond q ↔ s ∈ T.nodes B := by
    rw [show g 22 [lv s] = _ from e s]
    exact fixedPath_at B _ _
  have dom (x : Level) (q : P) :
      (exO ω₁ (fun s => g 22 [s] ⊓ g 29 [s,n,d.toNat,lv x])).atCond q ↔
        x ∈ T.along B n d := by
    constructor
    · intro a
      obtain ⟨r,_,s,u,b⟩ := (some_at ..).mp a q le_rfl
      obtain ⟨k,hk⟩ := (path s r).mp u
      exact ⟨k,by dsimp only at hk; rw [hk]; exact (packed_at W w T s s x x n d r).2.2.1.mp b⟩
    · rintro ⟨k,hk⟩
      let s := (B.node k).val
      exact exO_at (lv_lt s) ⟨(path s q).mpr ⟨k,rfl⟩,
        (packed_at W w T s s x x n d q).2.2.1.mpr hk⟩
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨(dom i p).mp a,(dom j p).mp b,(S.runs ..).mpr ?_⟩
    obtain ⟨q,_,z|z⟩ := c p le_rfl
    · exact Or.inl (Subtype.ext (lv_inj z))
    obtain ⟨r,_,s,u,v⟩ := (some_at ..).mp z q le_rfl
    obtain ⟨k,hk⟩ := (path s r).mp u
    exact Or.inr ⟨k,by dsimp only at hk; rw [hk]; exact ((packed_at W w T s s i j n d r).2.2.2.mp v).2⟩
  · rintro ⟨u,v,h⟩
    refine ⟨(dom i p).mpr u,(dom j p).mpr v,fun q _ => ⟨q,le_rfl,?_⟩⟩
    by_cases eq : i = j
    · exact Or.inl (congrArg lv eq)
    rcases (S.runs ..).mp h with a|⟨k,b⟩
    · exact (eq (congrArg Subtype.val a)).elim
    let s := (B.node k).val
    exact Or.inr (exO_at (lv_lt s) ⟨(path s q).mpr ⟨k,rfl⟩,
      (packed_at W w T s s i j n d q).2.2.2.mpr ⟨eq,b⟩⟩)

def decided (x : Value P) (d : Bool) := if d then x else xᶜ

variable (S : ∀ n d, T.AlongTree B n d) (r : ℕ → Value P)

structure BitLaw where
  path : ℕ → O → Value P
  paint : ℕ → Binary P
  branch : ∀ n d p, (decided (r n) d).atCond p → BranchLaw (S n d).tree p (path n)
  colors : ∀ n d p, (decided (r n) d).atCond p → PaintLaw (S n (!d)).tree p (paint n)

namespace BitLaw

def answer (u : BitLaw B S r) : Data P
  | 21 => fun xs => match xs with
    | [x,y] => fixedHeight T.tree x y
    | _ => ⊥
  | 22 => fun xs => match xs with
    | [x] => fixedPath B x
    | _ => ⊥
  | 23 => fun xs => match xs with
    | [n,x,y] => mix (r (number n)) (fixedHeight (S (number n) true).tree x y)
        (fixedHeight (S (number n) false).tree x y)
    | _ => ⊥
  | 24 => fun xs => match xs with
    | [n,x,y] => mix (r (number n)) (fixedHeight (S (number n) false).tree x y)
        (fixedHeight (S (number n) true).tree x y)
    | _ => ⊥
  | 25 => fun xs => match xs with
    | [n,x] => u.path (number n) x
    | _ => ⊥
  | 26 => fun xs => match xs with
    | [n,x,y] => u.paint (number n) x y
    | _ => ⊥
  | _ => ⊥

variable {B S r} (u : BitLaw B S r)

abbrev g := templateData T (unary (letters r)) (answer B S r u)

theorem tracks : Tracks B u.g := fun _ => rfl

theorem main_at (p : P) : (main u.g).atCond p :=
  (main_path B p).truth (r := mainRel u.g) (h := fixedHeight T.tree)
    ⟨fun {_} _ i j => main_rel _ _ _ i j _,fun {_} _ i j => fixedHeight_at _ i j _⟩

theorem side_at (n : ℕ) (d : Bool) (p : P) (v : (decided (r n) d).atCond p) :
    (positive u.g n d.toNat).atCond p ∧ (negative u.g n (!d).toNat).atCond p := by
  have path : (fun x => u.g 25 [n,x]) = u.path n := by
    change (fun x => u.path (number n) x) = _
    rw [number_nat]
  have paint : (fun x k => u.g 26 [n,x,k]) = u.paint n := by
    change (fun x k => u.paint (number n) x k) = _
    rw [number_nat]
  rw [positive,negative,path,paint]
  refine ⟨(u.branch n d p v).truth ⟨fun {_} _ i j => along_rel B (S n d) u.tracks i j _,?_⟩,
    (u.colors n d p v).truth ⟨fun {_} _ i j => along_rel B (S n (!d)) u.tracks i j _,?_⟩⟩
  · intro q l i j
    change (mix (r (number n)) (fixedHeight (S (number n) true).tree (lv i) (lv j))
      (fixedHeight (S (number n) false).tree (lv i) (lv j))).atCond q ↔ _
    rw [number_nat]
    cases d
    · exact (mix_right v _ _ q l).symm.trans (fixedHeight_at _ _ _ _)
    · exact (mix_left v _ _ q l).symm.trans (fixedHeight_at _ _ _ _)
  · intro q l i j
    change (mix (r (number n)) (fixedHeight (S (number n) false).tree (lv i) (lv j))
      (fixedHeight (S (number n) true).tree (lv i) (lv j))).atCond q ↔ _
    rw [number_nat]
    cases d
    · exact (mix_right v _ _ q l).symm.trans (fixedHeight_at _ _ _ _)
    · exact (mix_left v _ _ q l).symm.trans (fixedHeight_at _ _ _ _)

theorem sides_at (p : P) : (sides u.g).atCond p := by
  apply all_num.mpr
  intro n
  have e : u.g 6 [n] = r n := congrArg r (number_nat n)
  rw [e]
  refine ⟨(imp_at ..).mpr ?_,(imp_at ..).mpr ?_⟩
  · intro q _ h
    simpa only [Value.inf_at,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
      using u.side_at n true q h
  · intro q _ h
    simpa only [Value.inf_at,Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one]
      using u.side_at n false q h

include u in
theorem writes : Writes (groundKey P T) r :=
  fun p => ⟨p,le_rfl,answer B S r u,u.main_at p,u.sides_at p⟩

end BitLaw


end
end Moore.PsiBool
