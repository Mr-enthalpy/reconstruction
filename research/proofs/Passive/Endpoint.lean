import Passive.Orientation

/-! Two opposite trials at the same ratio, including the endpoints. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r Δ R δ : ℝ}
  {o : Fin d} {C : Θ → Camera d n} {θ : Θ}
  {norms : Θ → Ratios a b → Space n}
  {A : V k →ₗ[ℝ] Space n}

theorem trial {K H : Camera d n} {N : Ratios a b → Space n}
    (reg : Regular o K N τ L) (loc : Local C θ a b τ L R δ)
    (t : Ratios a b) (diff : Cap (H.op t - K.op t) δ)
    {x : Space d} (hx : Valid o x) :
    ∃ w u, ‖w‖ ≤ R ∧ |u| ≤ R ∧
      H.op t (x + plus (-w)) = K.op (t.val+u) (x + plus w) := by
  have ht := reg.scale
  have hl := reg.pos
  have hm : 0 ≤ invBound τ L := by unfold invBound; positivity
  obtain ⟨J,hj,solve⟩ := augment reg t hx
  have start := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2.2
    loc.nonneg) hm).trans loc.start
  obtain ⟨w,u,hw,hu,e⟩ := Split.collide parts diff reg.slope hj loc.nonneg hl.le hm
    loc.radius loc.contract start solve
  rw [add_sub_cancel,LinearMap.add_apply,LinearMap.smul_apply] at e
  exact ⟨w,u,hw,hu,by rw [shift];exact e⟩

/-- If both trials point outside, their displacements have the same sign.
The scalar mismatch must then be within the correction budget. -/
theorem endpoint {t u v B D z E : ℝ} (ht : t ∈ Set.Icc a b)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (margin : 2*R ≤ b-a)
    (bp : 0 ≤ B) (dp : 0 ≤ D) (bL : B ≤ 2*L) (dL : D ≤ 2*L)
    (hL : 0 ≤ L) (hr : 0 ≤ r)
    (f : |z-u*B| ≤ E) (g : |z+v*D| ≤ E)
    (one : t+u ∈ Set.Icc a b → |u| ≤ 2*r)
    (two : t+v ∈ Set.Icc a b → |v| ≤ 2*r) :
    |z| ≤ E+4*L*r := by
  obtain ⟨f1,f2⟩ := abs_le.mp f
  obtain ⟨g1,g2⟩ := abs_le.mp g
  by_cases a1 : t+u ∈ Set.Icc a b
  · have q := mul_le_mul (one a1) bL bp (by positivity)
    rw [← abs_of_nonneg bp,← abs_mul] at q
    obtain ⟨h1,h2⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases a2 : t+v ∈ Set.Icc a b
  · have q := mul_le_mul (two a2) dL dp (by positivity)
    rw [← abs_of_nonneg dp,← abs_mul] at q
    obtain ⟨h1,h2⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨u1,u2⟩ := abs_le.mp hu
  obtain ⟨v1,v2⟩ := abs_le.mp hv
  have lr := mul_nonneg hL hr
  rcases le_total (t+R) b with lo|hi
  · have p : u ≤ 0 := le_of_not_gt fun e => a1 ⟨by linarith [ht.1],by linarith⟩
    have q : v ≤ 0 := le_of_not_gt fun e => a2 ⟨by linarith [ht.1],by linarith⟩
    exact abs_le.mpr ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg q dp],
      by linarith [mul_nonpos_of_nonpos_of_nonneg p bp]⟩
  · have p : 0 ≤ u := le_of_not_gt fun e => a1 ⟨by linarith,by linarith [ht.2]⟩
    have q : 0 ≤ v := le_of_not_gt fun e => a2 ⟨by linarith,by linarith [ht.2]⟩
    exact abs_le.mpr ⟨by linarith [mul_nonneg p bp],by linarith [mul_nonneg q dp]⟩

theorem test_bound (reg : ∀ μ, Regular o (C μ) (norms μ) τ L)
    (loc : Local C θ a b τ L R δ) (vis : Visible C (norms θ) Δ)
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (ach : Can (Read (read A) (Obs o C a b ε)) r)
    (μ : Θ) (t : Ratios a b) {x : Space d} (hx : Valid o x) (hm : ‖x‖ ≤ 3/2) :
    |inner ℝ (norms θ t) ((C μ).op t x)| ≤ Δ*R+4*L*r := by
  have diff := loc.neighborhood μ t
  have rev : Cap ((C θ).op t - (C μ).op t) δ := by
    intro w
    rw [LinearMap.sub_apply,norm_sub_rev]
    exact diff w
  obtain ⟨w,u,hw,hu,e⟩ := trial (reg θ) loc t diff hx
  obtain ⟨q,v,hq,hv,f⟩ := trial (reg μ) loc t rev hx
  have lit {z : Space d} (h : ‖z‖ ≤ R) : Valid o (x + plus z) :=
    add_light hx (by linarith [loc.small]) h
  have neg {z : Space d} (h : ‖z‖ ≤ R) : ‖-z‖ ≤ R := by rwa [norm_neg]
  obtain ⟨N,unit,dot,normal,face⟩ := oriented (reg θ) loc t
  rw [← dot]
  have bound (ν : Θ) (z : Space d) (hz : Valid o z) :
      0 ≤ inner ℝ N ((C ν).slope z) ∧ inner ℝ N ((C ν).slope z) ≤ 2*L := by
    refine ⟨(show 0 ≤ τ/2 by linarith [(reg θ).scale]).trans (face ν z hz),?_⟩
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm _ _).trans
    rw [unit,one_mul,mul_comm]
    exact ((reg ν).slope z).trans (mul_le_mul_of_nonneg_left hz.2.2 (reg θ).pos.le)
  have remainder (z : Space d) (hz : ‖z‖ ≤ R) :
      |inner ℝ N ((C μ).op t (plus z))| ≤ Δ*R := by
    rw [dot]
    exact (vis μ t _ (fun i => le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((parts.small _).trans hz) hΔ)
  obtain ⟨h1,h2⟩ := bound θ _ (lit hw)
  obtain ⟨h3,h4⟩ := bound μ _ (lit hq)
  apply endpoint t.property hu hv loc.margin h1 h3 h2 h4 (reg θ).pos.le hr
  · have a := congrArg (fun y => inner ℝ N y) e
    dsimp only at a
    rw [shift,map_add ((C μ).op _),inner_add_right,inner_add_right,
        real_inner_smul_right,show inner ℝ N ((C θ).op t (x + plus w)) = 0 from
          normal _,zero_add] at a
    rw [← a,sub_add_cancel_left,abs_neg]
    exact remainder _ (neg hw)
  · have a := congrArg (fun y => inner ℝ N y) f
    dsimp only at a
    rw [shift,inner_add_right,real_inner_smul_right,map_add ((C μ).op _),inner_add_right,
        show inner ℝ N ((C θ).op t (x + plus (-q))) = 0 from normal _] at a
    have b := remainder _ hq
    obtain ⟨l,h⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    exact gap ach (exact_obs hε t.property (lit (neg hw)) μ)
      (exact_obs hε h (lit hw) θ) (congrArg (read A) e)
  · intro h
    exact gap ach (exact_obs hε t.property (lit (neg hq)) θ)
      (exact_obs hε h (lit hq) μ) (congrArg (read A) f)

#print axioms trial
#print axioms endpoint
#print axioms test_bound
end
end Passive.Sensor
