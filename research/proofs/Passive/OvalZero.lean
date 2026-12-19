import Passive.OvalFlux

namespace Passive.Ellipse.Family
noncomputable section
open Threshold Set Filter Topology
variable (F : Family) {e x : ℝ}

def star := critical F.a F.b
def G := secondChange F.star F.a F.b
def K := (F.b-F.a)*(1+F.a*F.b)

theorem star_range : 0 < F.star ∧ F.star < 1 := Threshold.range F.lo F.ab F.hi

theorem star_mem : F.star ∈ Icc (0:ℝ) 1 := ⟨F.star_range.1.le,F.star_range.2.le⟩

theorem gain : 0 < F.K := by
  have a := F.lo
  have b := F.lo.trans_lt F.ab
  have d := sub_pos.mpr F.ab
  unfold K
  positivity

theorem tuned_g : (F.tune F.star).g = F.G := by rw [g,F.tuned F.star_mem]; rfl

theorem drift : 0 < F.G := by
  rw [← F.tuned_g]
  exact ((F.tune F.star).at_threshold (F.tuned F.star_mem)).2

def Small (e : ℝ) := 0 < e ∧ e ≤ 1/64 ∧ 12000*e ≤ F.K*F.star ∧ 12000*e ≤ F.G

theorem eventually_small : ∀ᶠ e in 𝓝[>] (0:ℝ), F.Small e := by
  have t : Tendsto (fun e : ℝ => 12000*e) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun e : ℝ => 12000*e) (𝓝 0) (𝓝 (12000*0)) :=
      (continuous_const.mul continuous_id).tendsto (0:ℝ)
    simpa using t.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/64)),
    t.eventually_lt_const (mul_pos F.gain F.star_range.1),
    t.eventually_lt_const F.drift] with e l u v w
  exact ⟨l,le_of_lt u,v.le,w.le⟩

theorem brackets (h : F.Small e) :
    0 < F.curve e 0 ∧ F.curve e F.star ≤ -(e^2*F.G)/2 := by
  obtain ⟨p,q,r,s⟩ := h
  have m : e ∈ Icc (0:ℝ) (1/64) := ⟨p.le,q⟩
  have z (t : ℝ) : (F.tune t).value 0 = F.value 0 := by rw [zero,zero]; rfl
  have b : (F.tune 0).f = -(F.K*F.star) := by
    rw [f,F.tuned (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)]
    change F.K*(0-F.star) = _
    ring
  have g := (F.tune 0).below m (by rw [b,neg_neg]; exact r)
  rw [b,z] at g
  have j := (F.tune F.star).critical_drop m (F.tuned F.star_mem) (by rw [F.tuned_g]; exact s)
  rw [F.tuned_g,z] at j
  exact ⟨by unfold curve; linarith [mul_pos p (mul_pos F.gain F.star_range.1)], j⟩

def Root (e x : ℝ) := x ∈ Icc (0:ℝ) 1 ∧ F.curve e x = 0

theorem unique_root (h : F.Small e) : ∃! x, F.Root e x := by
  have m : e ∈ Icc (0:ℝ) (1/64) := ⟨h.1.le,h.2.1⟩
  obtain ⟨l,r⟩ := F.brackets h
  have j := F.drift
  have k := h.1
  have t : F.curve e F.star < 0 := by linarith [mul_pos (pow_pos k 2) j]
  have sub : Icc 0 F.star ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl F.star_range.2.le
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' F.star_range.1.le
    ((F.curve_continuous m).mono sub) (show (0:ℝ) ∈ Icc (F.curve e F.star) (F.curve e 0)
      from ⟨t.le,l.le⟩)
  exact ⟨x,⟨sub hx,eq⟩,fun y hy => (F.anti m k).injOn hy.1 (sub hx) (hy.2.trans eq.symm)⟩

#print axioms eventually_small
#print axioms unique_root
end
end Passive.Ellipse.Family
