import Neutral.LineScan
import Neutral.Lock

/-! Ground filtrations with decisions of their tail cutoffs below a base condition. -/
namespace Neutral.Random.Route
open Moore Moore.PsiBool Moore.Reading Moore.Branches Ordinal MeasureTheory Set
open Continuum (Value)
open Continuum.Value (some_at all_at)
open Continuum.StationaryName (RegularIn)
open Cardinal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Iteration.Table (Condition μ)} {C : Ω → LadderTable} {p : Condition μ}

def ht (s : Route) (i : I) : I := lev (otp (s.F.node i) ω₁)

theorem lv_ht (s : Route) (i : I) : lv (s.ht i) = otp (s.F.node i) ω₁ :=
  lv_lev (s.initial i).1

theorem mono (s : Route) : StrictMono s.ht := by
  intro i j e
  rw [← lv_ord,s.lv_ht,s.lv_ht]
  exact s.strict e

def seq (s : Route) (g : RegularIn ℵ₁ (Condition μ)) : Sequence (Condition μ) I where
  ht := s.ht
  occ _ _ := True
  down _ _ := trivial
  unique _ _ eq := s.mono.injective eq
  high p i := by
    let j := lev (Order.succ (lv i))
    have h : i < j := (lv_ord ..).mp (by
      rw [show lv j = Order.succ (lv i) from lv_lev ((isSuccLimit_omega 1).succ_lt (lv_lt i))]
      exact Order.lt_succ _)
    exact ⟨p,le_rfl,j,trivial,h.trans_le (s.mono.id_le j)⟩
  regular := g

theorem fixed (s : Route) (g : RegularIn ℵ₁ (Condition μ)) (i : I) (p : Condition μ) :
    (s.seq g).pick i p i := by
  induction i using WellFoundedLT.induction generalizing p with
  | ind i ih =>
    apply (s.seq g).picked.mpr
    refine ⟨⟨trivial,fun j k q _ y z => ?_⟩,fun q _ y z => ?_⟩
    · obtain rfl := (s.seq g).same z (ih j k q)
      exact s.mono k
    · exact s.mono.monotone (le_of_not_gt fun u =>
        (lt_irrefl _) (z.2 y u q le_rfl y (ih y u q)))

variable [IsFiniteMeasure μ] {r : Moore.Word} {s : Route}

def line (g : RegularIn ℵ₁ (Condition μ)) (h : Iteration.Ladder T) (l : Link T C)
    (z : (s.value μ C r).atCond p) : Line (Condition μ) I s.a s.b s.c T where
  hc := s.ma.trans (s.ab.trans s.bc)
  stream := s.seq g
  node := s.F.node
  chart i := Check.chart s.a s.b (s.F.node i)
  word := r
  enum i _ := i
  good i := Check.chart_ok _ _ (s.F.count i) (s.initial i)
  height i := lv_inj ((Check.chart_ok s.a s.b (s.F.count i) (s.initial i)).mu.length.symm.trans
    (s.lv_ht i).symm)
  limit := by
    intro δ q y lim m
    obtain rfl := (s.seq g).same m (s.fixed g δ q)
    exact (s.lv_ht _) ▸ (s.indices _ lim).1.2
  mono := by
    intro i j q x y v w e
    obtain rfl := (s.seq g).same v (s.fixed g i q)
    obtain rfl := (s.seq g).same w (s.fixed g j q)
    exact s.F.mono e.le
  cover q x := by
    obtain ⟨i,v⟩ := s.F.cover x
    exact ⟨q,le_rfl,i,i,s.fixed g i q,v⟩
  cont := by
    intro δ q y lim m x v
    obtain rfl := (s.seq g).same m (s.fixed g δ q)
    obtain ⟨i,k,b⟩ := s.F.cont _ lim x v
    exact ⟨q,le_rfl,i,k,i,s.fixed g i q,b⟩
  base := p
  tail := by
    intro δ q y a lim m
    obtain rfl := (s.seq g).same (s.fixed g δ q) m
    obtain ⟨v,w,t,b⟩ := (some_at ..).mp ((all_at ..).mp ((all_at ..).mp z δ) lim) q a
    refine ⟨v,w,t.val,t.property,?_⟩
    intro u k i e ti x d
    obtain rfl := (s.seq g).same (s.fixed g i u) d
    exact pair (s := s) h l lim e (Filter.Eventually.mono ((value_iff.mp b).down k)
      fun _ f => f.2 _ e ti)

end
end Neutral.Random.Route
