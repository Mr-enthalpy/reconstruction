import Passive.NodeLaw
import Passive.LongLimit

namespace Passive.Nodes
noncomputable section
open Filter Topology Real Set Rates Long Quantile
variable {k m n : ℕ} {a b : ℝ}

theorem absolute (lo : 0 ≤ a) (hi : b ≤ 1/4) (hn : 0 < n) (k : ℕ) :
    W a b k n ≤ best (Icc a b) k n ∧ best (Icc a b) k n ≤ 2*W a b k n := by
  have base : achieves (Icc a b) (0 : Leak.V k →ₗ[ℝ] Leak.V n) 2 := by
    refine ⟨by norm_num,fun t ht => ⟨0,?_⟩⟩
    rw [map_zero,sub_zero]
    exact (bounds lo hi hn ⟨t,ht⟩).2
  constructor
  · apply le_csInf (show {r | ∃ A : Leak.V k →ₗ[ℝ] Leak.V n, achieves (Icc a b) A r}.Nonempty
      from ⟨_,_,base⟩)
    rintro r ⟨A,hr,f⟩
    refine Leak.below ⟨hr,A,fun t => ?_⟩
    obtain ⟨v,hv⟩ := f t t.property
    exact ⟨v,hv.trans (le_mul_of_one_le_right hr (bounds lo hi hn t).1)⟩
  · apply Leak.fit_inf (by norm_num : (0:ℝ) < 2)
    rintro r ⟨hr,A,f⟩
    unfold best
    refine csInf_le ?_ ?_
    · exact ⟨0,fun _ ⟨_,h⟩ => h.1⟩
    refine ⟨A,by positivity,fun t ht => ?_⟩
    obtain ⟨v,hv⟩ := f ⟨t,ht⟩
    rw [mul_comm]
    exact ⟨v,hv.trans (mul_le_mul_of_nonneg_left (bounds lo hi hn ⟨t,ht⟩).2 hr)⟩

def K (k i : ℕ) := k*(i+1)
def N (k m i : ℕ) := K k i+1+K m i

theorem grows (hk : 0 < k) : Tendsto (K k) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_left (i+1) hk)) tendsto_id

theorem proportions (hk : 0 < k) (m : ℕ) :
    Tendsto (fun i => mass (N k m i) (K k i)) atTop (𝓝 ((k:ℝ)/(k+m:ℕ))) := by
  have w : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have z : Tendsto (fun i : ℕ => 1/((i+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp w)
  have g := (tendsto_const_nhds (x := (k:ℝ))).div (z.const_add ((k+m:ℕ):ℝ)) (by positivity)
  rw [add_zero] at g
  refine g.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply,mass,N,K,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  ring

theorem rate_best (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) (hk : 0 < k) (m : ℕ) :
    Rate (K k) (fun i => best (Icc a b) (K k i) (N k m i))
      (exp (-Q a b ((k:ℝ)/(k+m:ℕ)))) := by
  let d := fun i => N k m i - 2
  have hp (i) : 0 < K k i := by unfold K; positivity
  have e : (fun i => d i+2) = N k m := by
    funext i
    have := hp i
    unfold d N
    omega
  have r : Tendsto (fun i => mass (d i+2) (K k i)) atTop (𝓝 ((k:ℝ)/(k+m:ℕ))) := by
    simp_rw [show ∀ i, d i+2 = N k m i from congrFun e]
    exact proportions hk m
  have q := at_ratio lo ab hi (grows hk) hp
    (fun i => by rw [congrFun e i]; unfold N; omega : ∀ i, K k i < d i+2) r
  simp_rw [show ∀ i, d i+2 = N k m i from congrFun e] at q
  apply Rates.compare (grows hk) q (fun _ => wn _ _ _ _) one_pos (by norm_num : (0:ℝ) < 2)
  intro i
  rw [one_mul]
  exact absolute lo hi (by unfold N; omega) _

#print axioms rate_best
end
end Passive.Nodes
