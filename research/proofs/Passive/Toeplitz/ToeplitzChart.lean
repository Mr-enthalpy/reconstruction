import Passive.Toeplitz.ToeplitzRays

namespace Passive.Toeplitz
noncomputable section
open Real Ray Set Filter
open scoped Topology

/-- An oriented real branch of the given disk chart, extending a little beyond b.
The coordinate is normalized at -a, not at the origin. -/
structure Chart (G : Gauge) where
  a : ℝ
  b : ℝ
  c : ℝ
  pa : 0 ≤ a
  ab : a < b
  bc : b < c
  ψ : ℂ → ℂ
  φ : ℂ → ℂ
  y : ℝ → ℝ
  hd : DifferentiableOn ℂ ψ (G.region 0)
  maps : MapsTo ψ (G.region 0) disk
  di : DifferentiableOn ℂ φ disk
  image : MapsTo φ disk (G.region 0)
  inv : LeftInvOn φ ψ (G.region 0)
  seg : ∀ u ∈ Icc a c, -(u:ℂ) ∈ G.region 0
  real_axis : ∀ u ∈ Icc a c, ψ (-(u:ℂ)) = y u
  origin : y a = 0
  mono : StrictMonoOn y (Icc a c)

namespace Chart
variable {G : Gauge} (H : Chart G)

abbrev I := Icc H.a H.b
def z (u : H.I) : ℂ := -(u.val:ℂ)
def r := H.y H.b
def δ := 1-G.ρ (-(H.b:ℂ))

theorem amin : H.a ∈ Icc H.a H.c := left_mem_Icc.mpr (H.ab.trans H.bc).le
theorem bmem : H.b ∈ Icc H.a H.c := ⟨H.ab.le,H.bc.le⟩
theorem pb : 0 < H.b := H.pa.trans_lt H.ab
theorem rp : 0 < H.r := H.origin ▸ H.mono H.amin H.bmem H.ab

theorem lift (u : ℝ) (h : u ∈ Icc H.a H.c) : H.φ (H.y u) = -(u:ℂ) := by
  rw [← H.real_axis u h]
  exact H.inv (H.seg u h)

theorem range (u : ℝ) (h : u ∈ Icc H.a H.c) : H.y u ∈ Ico 0 1 := by
  have m := H.maps (H.seg u h)
  rw [H.real_axis u h,disk,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at m
  exact ⟨H.origin ▸ H.mono.monotoneOn H.amin h h.1,(abs_lt.mp m).2⟩

theorem rq : H.r < 1 := (H.range H.b H.bmem).2

theorem dp : 0 < H.δ := by
  have h := H.seg H.b H.bmem
  change G.ρ (-(H.b:ℂ)) < 1-0 at h
  unfold δ;linarith

theorem margin (u : H.I) : G.ρ (H.z u) ≤ 1-H.δ := by
  have s : ∀ x : ℝ, 0 ≤ x → G.ρ (-(x:ℂ)) = x*G.ρ (-1) := fun x hx => by
    simpa using G.scale x hx (-1)
  rw [z,δ,sub_sub_cancel,s _ H.pb.le,s _ (H.pa.trans u.property.1)]
  exact mul_le_mul_of_nonneg_right u.property.2 (G.nn _)

theorem cont : ContinuousOn H.y (Icc H.a H.c) := by
  have t : Continuous (fun u : ℝ => -(u:ℂ)) := by fun_prop
  have j := H.hd.continuousOn.comp t.continuousOn H.seg
  refine (Complex.continuous_re.comp_continuousOn j).congr ?_
  intro x hx
  simp [H.real_axis x hx]

theorem surj (x : ℝ) (h : x ∈ Icc 0 H.r) : ∃ i, H.ψ (H.z i) = x := by
  have c := H.cont.mono (Icc_subset_Icc le_rfl H.bc.le)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc H.ab.le c (show x ∈ Icc (H.y H.a) (H.y H.b)
    by rw [H.origin];exact h)
  exact ⟨⟨u,hu⟩,(H.real_axis u ⟨hu.1,hu.2.trans H.bc.le⟩).trans (by rw [e])⟩

theorem endpoint : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ H.b+η ≤ H.c ∧
    ∀ u ∈ Icc H.b (H.b+η), H.y u-H.r ≤ K*(u-H.b) := by
  have v := H.hd.differentiableAt ((G.opened 0).mem_nhds (H.seg H.b H.bmem))
  obtain ⟨K,kp,h⟩ := v.isBigO_sub.exists_pos
  obtain ⟨d,p,b⟩ := Metric.eventually_nhds_iff.mp h.bound
  let η := min (d/2) (H.c-H.b)
  have l : H.b+η ≤ H.c := by linarith [min_le_right (d/2) (H.c-H.b)]
  refine ⟨K,η,kp,lt_min (by positivity) (sub_pos.mpr H.bc),l,fun u hu => ?_⟩
  have a : ‖-(u:ℂ) - -(H.b:ℂ)‖ = u-H.b := by
    rw [neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu.1)]
  have j := b (y := -(u:ℂ)) (by rw [dist_eq_norm,a];linarith [hu.2,min_le_left (d/2) (H.c-H.b)])
  rw [H.real_axis u ⟨H.ab.le.trans hu.1,hu.2.trans l⟩,H.real_axis _ H.bmem,a,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at j
  exact (le_abs_self _).trans j

#print axioms endpoint
end Chart
end
end Passive.Toeplitz
