import Passive.Intersection

namespace Passive.Exterior
noncomputable section
open Polynomial Finset Sensor Principal Real Arc Cosine
variable {n k : ℕ} {a b h : ℝ}

theorem wall_small (ab : a < b) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-b) (-a)) :
    |(wall a b k).eval z| ≤ 1 := by
  obtain ⟨θ,rfl⟩ := reach ab hz
  rw [on_wall ab]
  exact abs_cos_le_one _

theorem wall_big (lo : 0 ≤ a) (ab : a < b) (hh : 0 ≤ h) {z : ℝ}
    (hz : h ≤ z) (k : ℕ) :
    exp (k*rate a b h)/2 ≤ (wall a b k).eval z := by
  have ha : 1 ≤ offset a b := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
  have hb : 0 ≤ scale a b := div_nonneg (by norm_num) (sub_nonneg.mpr ab.le)
  obtain ⟨_,e⟩ := inverse (show 1 ≤ offset a b + scale a b * h from
    ha.trans (le_add_of_nonneg_right (mul_nonneg hb hh)))
  calc
    _ ≤ (wall a b k).eval h := by
      rw [wall,hyper e.symm,cosh_eq,rate]
      linarith [exp_pos (-((k:ℝ)*height (offset a b+scale a b*h)))]
    _ ≤ _ := by
      rw [eval_eq_sum_range,eval_eq_sum_range z]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hz i)
        (Exterior.positive ha hb _ _).1

theorem extrapolate {m : ℕ} {p : ℝ[X]} {M : ℝ}
    (hh : 0 ≤ h) (hu : h < 1) (d : p.natDegree < m)
    (bd : ∀ z ∈ Set.Icc h 1, |p.eval z| ≤ M) {z : ℝ} (hz : |z| ≤ 1) :
    |p.eval z| ≤ m * (m * (2*M*exp (m*rate h 1 1))) := by
  let q := p.comp (-X)
  have deg : q.natDegree < m := by simpa [q,natDegree_comp] using d
  have bound (t : ℝ) (ht : t ∈ Set.Icc (-(1:ℝ)) (-h)) : |q.eval t| ≤ M := by
    simpa [q,eval_comp] using bd (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have e : p.eval z = q.eval (-z) := by simp [q,eval_comp]
  rw [e,eval_eq_sum_range' deg]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range m)
    (fun i => |q.coeff i * (-z)^i|) (m*(2*M*exp (m*rate h 1 1))) (by
      intro i _
      simp only [abs_mul,abs_pow,abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)).trans
        (coefficients hh hu deg bound i))

theorem upper (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hh : 0 ≤ h) (hu : h < 1) (hk : k < n) :
    √((family n ab 0).eigen hk) ≤
      4*(n:ℝ)^3 * exp (((n-k:ℕ):ℝ)*rate h 1 1 - k*rate a b h) := by
  let M := family n ab 0
  let L : ℝ := M.eigen hk
  let W := wall a b k
  have nz : W ≠ 0 := by
    intro e
    have q := wall_big lo ab hh le_rfl k
    rw [show wall a b k = 0 from e,eval_zero] at q
    exact (not_lt_of_ge q) (by positivity)
  obtain ⟨v,p,ne,d,e,large⟩ := intersect (symmetric M.cont) hk W (deg _ _ _) nz
  let R := 2*(n:ℝ)*‖v‖ / exp (k*rate a b h)
  have bd (z : ℝ) (hz : z ∈ Set.Icc h 1) : |p.eval z| ≤ R := by
    have w := wall_big lo ab hh hz.1 k
    have u := side v (show |z| ≤ 1 by rw [abs_of_nonneg (hh.trans hz.1)]; exact hz.2)
    rw [e,eval_mul,abs_mul] at u
    have q := (mul_le_mul_of_nonneg_right (w.trans (le_abs_self _))
      (abs_nonneg (p.eval z))).trans u
    unfold R
    rw [le_div_iff₀ (exp_pos _)]
    linarith
  let m : ℝ := (n-k:ℕ)
  let G := exp (m*rate h 1 1)
  let r := m*(m*(2*R*G))
  have mean := M.mean v r (by
    intro t
    change |inner ℝ (raw n 0 t.val) v| ≤ _
    rw [← value,e,eval_mul,abs_mul]
    have w := wall_small ab k (show -t.val ∈ Set.Icc (-b) (-a) from
      ⟨neg_le_neg t.property.2,neg_le_neg t.property.1⟩)
    apply (mul_le_of_le_one_left (abs_nonneg _) w).trans
    exact extrapolate hh hu d bd (by
      rw [abs_neg,abs_of_nonneg (lo.trans t.property.1)]
      linarith [t.property.2]))
  have mn : 0 ≤ m := by unfold m; positivity
  have gn : 0 < G := exp_pos _
  have rn : 0 ≤ R := by unfold R; positivity
  have non : 0 ≤ r := by unfold r; positivity
  have lim : √L*‖v‖ ≤ r := by
    rw [← sq_le_sq₀ (by positivity) non,mul_pow,sq_sqrt (Arc.positive ab 0 hk).le]
    exact large.trans mean
  have le : m ≤ n := by unfold m; exact_mod_cast Nat.sub_le n k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  apply lim.trans
  calc
    r ≤ (n:ℝ)*((n:ℝ)*(2*R*G)) := by unfold r; gcongr
    _ = _ := by
      unfold R G m
      rw [exp_sub]
      ring

#print axioms upper
end
end Passive.Exterior
