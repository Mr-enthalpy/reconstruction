import Passive.LandenCaps
import Passive.OvalAttain

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory
variable (I : Rim)

theorem energy_floor : -log I.R ≤ I.V := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-log I.R)
  have u : exp (-(n:ℝ)) ≤ I.R := (le_log_iff_exp_le I.pos).mp (by linarith)
  obtain ⟨μ,i,h⟩ := I.normal.equilibrium
  have m (p : I.normal.X × I.normal.X) : -log I.R ≤ I.normal.K n p := by
    rw [to_costD,costD]
    apply neg_le_neg
    apply log_le_log ((exp_pos _).trans_le (le_max_left ..))
    apply max_le u
    have l (x y : I.normal.X) (g : x ≤ y) : distR x y ≤ I.R := by
      have k : x.val ≤ y.val := g
      rw [distR,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr k)]
      exact (radius_range (box x).1 k (box y).2).2.trans y.property.2
    rcases le_total p.1 p.2 with g|g
    · exact l _ _ g
    rw [show distR p.1 p.2 = distR p.2 p.1 by unfold distR; rw [abs_sub_comm,mul_comm]]
    exact l _ _ g
  have e := integral_mono (μ := μ.prod μ) (integrable_const (-log I.R))
    ((I.normal.K n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) m
  rw [← I.invariant]
  simpa [measureReal_def] using e.trans (h n)

def reference : Rim := ⟨0,1/2,le_rfl,by norm_num,le_rfl⟩

theorem energy_ceiling : I.V ≤ reference.V + (log 2-log I.R) := by
  let f : reference.X → I.normal.X := fun x =>
    ⟨I.R*x.val,mul_nonneg I.pos.le (box x).1,
      mul_le_of_le_one_right I.pos.le (by linarith [(box x).2])⟩
  have c : Continuous f := by unfold f; fun_prop
  have h (n : ℕ) (p : reference.X × reference.X) :
      I.normal.K n (Prod.map f f p) ≤ reference.K n p + (log 2-log I.R) := by
    obtain ⟨x,y⟩ := p
    change cut n (disk (I.R*x.val) (I.R*y.val)) (I.R*x.val) (I.R*y.val) ≤
      cut n (disk x.val y.val) x.val y.val + _
    have r := log_le_log I.pos (show I.R ≤ 2 by linarith [I.half])
    by_cases g : x.val = y.val
    · rw [g,cut_same,cut_same]; linarith
    have u := box (f x)
    have v := box (f y)
    have j : disk (I.R*x.val) (I.R*y.val) ≤ 0 :=
      log_nonpos (sep u.1 u.2 v.1 v.2).le (sub_le_self _ (mul_nonneg u.1 v.1))
    have k : -log 2 ≤ disk x.val y.val := by
      rw [← log_inv,disk]
      exact log_le_log (by norm_num) (by
        linarith [mul_le_mul (box x).2 (box y).2 (box y).1 (by norm_num)])
    rw [cut_off (mt (mul_left_cancel₀ I.pos.ne') g),cut_off g,min_add,
      ← mul_sub,abs_mul,abs_of_pos I.pos,log_mul I.pos.ne' (abs_pos.mpr (sub_ne_zero.mpr g)).ne']
    exact min_le_min (by linarith) (by linarith)
  rw [← I.invariant]
  exact compare_inf c h reference.equilibrium

#print axioms energy_floor
#print axioms energy_ceiling
end
end Passive.Ellipse.Rim
