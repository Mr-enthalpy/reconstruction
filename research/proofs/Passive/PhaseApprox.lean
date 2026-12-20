import Passive.PhaseLift
import Passive.PhaseBoundary

namespace Passive.Aperture
noncomputable section
open Finset Filter Topology Real

def tail (S : Finset ℤ) := (∑' j, |profile j|) - ∑ j ∈ S, |profile j|

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  simpa [tail,HasSum] using
    (tendsto_const_nhds (x := ∑' j, |profile j|)).sub profile_mass.1.hasSum

theorem lift_error (S : Finset ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    |(symbol profile w / w).re - (liftPoly S w).re| ≤ tail S := by
  have a := (wave_control hw profile_mass.1).1
  have e : (liftPoly S w).re = ((∑ j ∈ S, wave profile w j)/w).re := by
    rw [liftPoly,Complex.re_sum,Finset.sum_div,Complex.re_sum]
    exact sum_congr rfl fun j _ => circle_fold hw j
  rw [e,← Complex.sub_re,← sub_div]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,hw,div_one,symbol,← a.sum_add_tsum_compl (s := S),add_sub_cancel_left,tail,
    ← profile_mass.1.sum_add_tsum_compl (s := S),add_sub_cancel_left]
  have c := profile_mass.1.subtype (↑S : Set ℤ)ᶜ
  simpa only [wave_norm hw] using
    (norm_tsum_le_tsum_norm (f := fun j : ↥((↑S : Set ℤ)ᶜ) => wave profile w j)
      (by simp only [wave_norm hw];exact c))

theorem approximation {b ε : ℝ} (hb : 0 < b) (hu : b ≤ 1/4) (he : 0 < ε) :
    ∃ S : Finset ℤ, tail S ≤ ε ∧
      |(liftPoly S (-↑b)).re-Coherent.seriesJ (-b)| ≤ ε := by
  have a := lift_endpoint (x := -b) (by linarith) (by rw [abs_neg,abs_of_pos hb];linarith)
  obtain ⟨S,u,v⟩ := ((tail_zero.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp a ε he)).exists
  rw [Real.dist_eq,Complex.ofReal_neg] at v
  exact ⟨S,u.le,v.le⟩

theorem lift_cont (S : Finset ℤ) : Differentiable ℂ (liftPoly S) := by
  unfold liftPoly
  fun_prop

theorem nearby {ε : ℝ} (he : 0 < ε) (S : Finset ℤ) :
    ∃ d : ℝ, 0 < d ∧ ∀ w z : ℂ, ‖w‖ = 1 → ‖z-w‖ < d →
      |(z^2).re-(w^2).re| ≤ ε ∧ |(liftPoly S z).re-(liftPoly S w).re| ≤ ε := by
  have k := isCompact_closedBall (0:ℂ) 2
  have c : Continuous (fun z : ℂ => z^2) := by fun_prop
  obtain ⟨u,pu,au⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous c.continuousOn) ε he
  obtain ⟨v,pv,av⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous (lift_cont S).continuous.continuousOn) ε he
  refine ⟨min 1 (min u v),by positivity,?_⟩
  intro w z hw hd
  simp only [lt_min_iff] at hd
  have a : w ∈ Metric.closedBall (0:ℂ) 2 := by simp [hw]
  have b : z ∈ Metric.closedBall (0:ℂ) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [hd.1,norm_sub_norm_le z w]
  rw [← dist_eq_norm] at hd
  have r := au z b w a hd.2.1
  have t := av z b w a hd.2.2
  rw [dist_eq_norm] at r t
  rw [← Complex.sub_re,← Complex.sub_re]
  exact ⟨(Complex.abs_re_le_norm _).trans r.le,(Complex.abs_re_le_norm _).trans t.le⟩

#print axioms approximation
#print axioms nearby
#print axioms lift_error
end
end Passive.Aperture
