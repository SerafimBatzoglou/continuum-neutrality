import PaperII.HighSecondGame

/-! # Moving target words and restricted product density

A chart keeps its geometric data while the words presenting the key
are decided along with the tests. A product extension need only be
available below the current prefix, at the chosen auxiliary diagram.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Iteration.Chart
open Moore.Traces Ordinal Moore.Reading Set Moore.Successor
open Moore.Game.Forced (Along ChainAt)
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
    {X Z J : Type} [PartialOrder X] [OrderBot X]
    {F : Language A L (Set (Plan A L)) B} {i : O}
    {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}

structure Setup (V : Chart F i P) (R : Presentation F i) : Prop where
  nil : P.body ⊥ = ∅
  stamp : ∀ j : c.ToType, V.item (P.stamp j) = F.obj j.toOrd.val
  along : ∀ (p : Cond _ R) (q : Stage.Step X Z J), Along p fun g =>
    ∃ (E : J → LadderTable) (key : Key) (word : X → Word),
      (∀ j x, x ≠ ⊥ → Presents (oscillation (E j) a b c hc) (P.node x) (word x) key) ∧
      (∀ y ∈ q.nodes, y ≠ ⊥ → ∀ t ∈ q.tests y, ∀ x, x ≠ ⊥ → x < y →
        (F.read (Order.succ i) (Cond.plan '' g) (V.label t.1) (V.node y) (V.node x) ↔
          Pass (E t.1) a b hc (P.node x) (P.node y) (word y))) ∧
      (∀ j x y, x ≠ ⊥ → x < y → PairOK (E j) a b (P.node x) (P.node y)) ∧
      ∀ m, m ≠ ⊥ → Game.Cuts.Ladders a b (P.node m) E

variable {R : Presentation F i}

theorem Setup.along_shields {V : Chart F i P} (u : Setup V R) (K₀ : Game.Cuts a b c)
    (p₀ : Cond _ R) (d : Stage.Step X Z J) :
    Game.Forced.Along p₀ fun G => ∀ m, Successor.Master (V.frame (Cond.plan '' G)) d m →
      ∃ B : Finset Z, ↑B ⊆ P.body m ∧ (∀ x ∈ d.nodes, x < m → ↑(d.dec x) ⊆ (↑B : Set Z)) ∧
        ∀ H : Finset c.ToType → Skolem.Sparse R c.ToType, Skolem.Safe K₀ H (P.node m) G →
          ∃ p ∈ G, ∃ t : Finset c.ToType, ↑t ⊆ P.node m ∧ ∃ g : X → Finset Z,
            (∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ (↑B : Set Z) ∪ P.stamp '' (↑t : Set c.ToType)) ∧
            ∀ r ≤ p, Shields (V.frame (Cond.plan '' G)) d m
              (fun y => P.node y ⊆ (H t).output r) g := by
  apply (u.along p₀ d).mono
  rintro G _ ⟨E,key,t,pr,read,pair,lad⟩ m master
  let targetStage : Stage X Z J a b hc key :=
    ⟨P.body,P.mono,P.stamp,E,P.ht,P.inc,P.node,P.proj,P.count,P.initial,P.align,pair,t,pr,
      fun j x hx => (lad x hx).mu j⟩
  let W : Chart F i targetStage :=
    ⟨V.node,V.injective,V.legal,V.allNodes,V.below,V.height,V.item,V.level,V.allItems,
      V.contains,V.label,V.named,V.allLabels⟩
  exact W.shields K₀ (E := E) (d := d) (m := m) (G := G) read pair lad master

variable {U : Type} [Preorder U] {H : Skeleton A L B} {D : O → Signals A L}
    {Q : Presentation (H.language D) i}
    (V : Chart (H.language D) i P) {E : DenseFamily A L U}

omit [Preorder U] in
theorem Setup.node_marks (setup : Setup V Q) {m : X} {S : Set (Tag A L U)}
    (nm : m ≠ ⊥) (em : V.node m = H.proj (objects S) (Order.succ i)) :
    P.node m = points c S (H.language D) := by
  ext j
  rw [P.proj,← (V.traces nm em).2]
  change Tag.raw (V.item (P.stamp j)) ∈ S ↔ _
  rw [setup.stamp]
  rfl

def DenseAt (E : DenseFamily A L U) (s : U) (p : Cond (H.language D) Q) : Prop :=
  ∀ r, Good (H.language D) (Order.succ i) r → Through (H.language D) i r p.plan →
    ∃ u t, Good (H.language D) (Order.succ i) u ∧
      Through (H.language D) (Order.succ i) u r ∧ t ≤ s ∧ E u t

variable (M : V.Picks Q E) (b : Option L) (s : U) (l : X) (d e : Stage.Step X Z J)

theorem obtainPair {p₀ : Cond _ Q} (hd : DenseAt E s p₀)
    (ext : Successor.Ext d e) (p : Cond _ Q) (le : p ≤ p₀) (h : V.Possible b d p) :
    ∃ q ≤ p, V.Found M b s l d e q := by
  obtain ⟨⟨w,valid⟩,z,hz,pz,zl⟩ := h
  have f := H.persistent D
  have ii := (Order.lt_succ i).le
  obtain ⟨u,hu,uz,up⟩ := reduction _ f ii hz p.good pz
  obtain ⟨r,t,hr,ru,ts,yes⟩ := hd u hu (through_trans _ f up le)
  obtain ⟨a,ha,ar,_⟩ := restrict _ f ii hr
  obtain ⟨v,rfl⟩ := Q.cover ha
  have vp : v ≤ p := through_trans _ f ar (through_trans _ f (through_shrink _ ii ru) up)
  have rz := through_trans _ f ru uz
  have iq : InQuotient (H.language D) i {v.plan} r :=
    ⟨hr,admits_succ _ f ar (H.sat_self _ _)⟩
  have loc := local_last _ f iq
  have le := ext_last _ iq rz
  rw [zl] at le
  have le' : Ext (H.language D) i w (last (H.language D) i r) (V.code d b) :=
    ⟨le.1,le.2.1,le.2.2⟩
  obtain ⟨k,hk⟩ := V.decode loc d
  let x : Answer A L X Z J U := ⟨r,t,k⟩
  let j : Query X Z J := ⟨e,l,pattern k l⟩
  have ke := V.decoded_ext hk le' valid
  have aa : V.Accept E j v x := by
    refine ⟨hr,yes,ar,V.decoded_code loc hk rfl,ke.trans ext,rfl,?_⟩
    intro g mem
    have live : InQuotient (H.language D) i g r := ⟨hr,admits_succ _ f ar mem⟩
    exact V.decoded_valid (local_last _ f live) hk
  obtain ⟨q,qv,y,mem,com⟩ := M.find j v x aa
  exact ⟨q,qv.trans vp,x,y,Accept.down _ _ _ _ qv aa,ke,le.2.2,ts,mem,com⟩

theorem pairAlong (ext : Successor.Ext d e) (p : Cond _ Q) (hd : DenseAt E s p) :
    Along p fun G => Successor.Valid (V.frame (imageOf H Q G)) d →
      V.Seen (imageOf H Q G) d → (H.language D).allowed (Order.succ i) (imageOf H Q G) b →
      ∃ q ∈ G, V.Found M b s l d e q := by
  apply (Along.respond (p := p) (V.Possible b d) (V.Found M b s l d e)
    (by
      rintro q r rq ⟨v,z,hz,l,h⟩
      exact ⟨v,z,hz,through_trans _ (H.persistent D) rq l,h⟩)
    (fun q le => obtainPair V M b s l d e hd ext q le)).mono
  intro G chain resp valid seen allowed
  have f := H.persistent D
  have pref := H.filter D (directed_image H Q ⟨p,chain.mem⟩ chain.dir)
  obtain ⟨u,hu⟩ := pref.nonempty
  obtain ⟨z,hz,_,eq⟩ := realize _ f pref (V.code_valid valid seen b allowed) hu
  obtain ⟨_,⟨r,m,rfl⟩,l⟩ := hz.2
  exact resp ⟨r,m,⟨_,valid⟩,z,hz.1,(H.through D i _ _).mpr l,eq⟩

variable {m : X}
theorem allPairs (p : Cond _ Q) (hd : DenseAt E s p) (cnt : (P.body m).Countable) :
    Along p fun G => ∀ g : X → Finset Z, (∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ P.body m) →
      Successor.Valid (V.frame (imageOf H Q G)) (trim d m g true) →
      V.Seen (imageOf H Q G) (trim d m g true) →
      (H.language D).allowed (Order.succ i) (imageOf H Q G) b →
      ∃ q ∈ G, V.Found M b s l (trim d m g true) (trim d m g false) q := by
  let N := restriction d m
  let T := ↥(Stage.FiniteParts (P.body m))
  let _ : Countable T := (Stage.parts_count cnt).to_subtype
  let restore (f : N → T) (x : X) := if h : x ∈ N then (f ⟨x,h⟩).val else ∅
  have a := Along.count fun f : N → T =>
    pairAlong V M b s l _ _ (trim_ext d m (restore f)) p hd
  apply a.mono
  intro G _ h g sub
  let f : N → T := fun x => ⟨g x.val,sub x.val (Finset.mem_filter.mp x.property).1
    (Finset.mem_filter.mp x.property).2⟩
  have eq (v : Bool) : trim d m g v = trim d m (restore f) v := by
    unfold trim
    congr 1
    funext x
    by_cases hx : x ∈ d.nodes ∧ x < m
    · have hn : x ∈ N := Finset.mem_filter.mpr hx
      simp [restore,hn,f]
    simp [hx]
  rw [eq true,eq false]
  exact h f

end
end PaperII.HighSecond
