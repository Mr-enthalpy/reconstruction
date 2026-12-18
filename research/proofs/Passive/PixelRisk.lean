import Passive.Shift
import Passive.Pixels

/-! From finite leakage and a column identity to the noisy risk in the
actual sensor coordinates. The ray scale may vary with the ratio. -/
namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {I : Type} {n d k : ℕ} {a b τ L ε η c l u : ℝ}
  {h : ℤ → ℝ} {C : Camera d n} {N : Ratios a b → Space n}
  {F : V n →ₗ[ℝ] V n} {v : V n} {z : Ratios a b → ℝ}

theorem rescale_fit {x y : I → V n} {r : ℝ}
    (co : ∀ i, ∃ s : ℝ, y i = s • x i) (fit : Fits k x r) : Fits k y r := by
  obtain ⟨hr,A,hA⟩ := fit
  refine ⟨hr,A,fun i => ?_⟩
  obtain ⟨s,e⟩ := co i
  obtain ⟨q,hq⟩ := hA i
  refine ⟨s • q,?_⟩
  rw [e,map_smul,← smul_sub,scale,scale]
  linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg s)]

theorem ray_scale {x y : I → V n} (co : ∀ i, ∃ s : ℝ, y i = s • x i)
    (ne : ∀ i, y i ≠ 0) : width k x = width k y := by
  have rev (i : I) : ∃ s : ℝ, x i = s • y i := by
    obtain ⟨s,e⟩ := co i
    have hs : s ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at e
      exact ne i e
    exact ⟨s⁻¹,by rw [e,inv_smul_smul₀ hs]⟩
  unfold width
  congr 1
  exact Set.ext fun _ => ⟨rescale_fit co,rescale_fit rev⟩

def WindowColumns (C : Camera d n) (η : ℝ) (h : ℤ → ℝ) (z : Ratios a b → ℝ) :=
  ∀ (t : Ratios a b) (j : ℕ), j+1 < n →
    ∃ (x : Space d) (r : ℝ), r ≠ 0 ∧
      coords n (C.op t x) = r • (col n h (j+1) - z t • col n h j + η • col n h (j-1))

theorem pixel_width {o : Fin d} (reg : Regular o C N τ L)
    (cols : WindowColumns C η h z) (hn : 2 ≤ n) (dual : Dual h F) (sp : Spill h v)
    (hl : 0 < l) (hu : 0 < u) (bd : Bounds F l u)
    (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (safe : η^2 * E v ≤ c^2 * (1-η^2)) (k : ℕ) :
    let W := width k (curve N)
    let X := width k (fun t => ray n η (z t))
    l*(1-c)*W ≤ u*(1+c)*X ∧ l*(1-c)*X ≤ u*(1+c)*W := by
  have co (t : Ratios a b) : ∃ r : ℝ, curve N t = r • F (T η v (ray n η (z t))) := by
    apply ((pixel_line hn dual sp hl bd _ hi hc ht safe).2 _).mp
    intro j hj
    obtain ⟨x,r,nz,eq⟩ := cols t j hj
    have ann : dot (curve N t) (coords n (C.op t x)) = 0 := by
      have g := reg.normal t x
      rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct] at g
      simpa [curve,coords,dot,dotProduct] using g
    rw [eq] at ann
    unfold dot at ann ⊢
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ r,
      ← Finset.mul_sum] at ann
    exact (mul_eq_zero.mp ann).resolve_left nz
  have eq : width k (fun t => F (T η v (ray n η (z t)))) = width k (curve N) := by
    apply ray_scale co
    intro t e
    have q : len (curve N t) = 1 := (norm_coords _).trans (reg.unit t)
    rw [e] at q
    simp [len,E] at q
  have both := theorem18 hl hu bd v hi hc ht safe k z
  dsimp only at both
  rw [eq] at both
  exact both

theorem clipped {p q x y r : ℝ} (hp : 0 < p) (cmp : p ≤ q)
    (h : p*x ≤ q*y) (he : 0 ≤ ε) (hr : 0 ≤ r) :
    p*min r (x+ε) ≤ q*min r (y+ε) := by
  rcases le_total r (y+ε) with m|m
  · rw [min_eq_left m]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le).trans
      (mul_le_mul_of_nonneg_right cmp hr)
  · rw [min_eq_right m]
    linarith [mul_le_mul_of_nonneg_left (min_le_right r (x+ε)) hp.le,
      mul_le_mul_of_nonneg_right cmp he]

theorem pixel_risk {o : Fin d} (reg : Regular o C N τ L)
    (cols : WindowColumns C η h z) (hn : 2 ≤ n) (dual : Dual h F) (sp : Spill h v)
    (hl : 0 < l) (hu : 0 < u) (bd : Bounds F l u)
    (hi : η^2 < 1) (hc : 0 ≤ c) (ht : c < 1)
    (safe : η^2 * E v ≤ c^2 * (1-η^2)) (hε : 0 ≤ ε) (short : b-a ≤ 1) (k : ℕ) :
    let S := min (b-a) (width k (fun t => ray n η (z t))+ε)
    let J := risk o (fun _ : Unit => C) a b ε k
    τ*(l*(1-c))*S ≤ 6*(u*(1+c))*J ∧ τ*(l*(1-c))*J ≤ 4*L*(u*(1+c))*S := by
  obtain ⟨m,g⟩ := pixel_width reg cols hn dual sp hl hu bd hi hc ht safe k
  have hp := mul_pos hl (sub_pos.mpr ht)
  have hq := mul_pos hu (show 0 < 1+c by linarith)
  have cmp : l*(1-c) ≤ u*(1+c) := by
    let t : Ratios a b := ⟨a,le_rfl,reg.interval.le⟩
    have e : len (curve N t) = 1 := (norm_coords _).trans (reg.unit t)
    have low := (bd (curve N t)).1.trans (bd (curve N t)).2
    rw [e] at low
    linarith [mul_nonneg hl.le hc,mul_nonneg hu.le hc]
  have fw := clipped hp cmp m hε (sub_nonneg.mpr reg.interval.le)
  have bw := clipped hp cmp g hε (sub_nonneg.mpr reg.interval.le)
  obtain ⟨low,high⟩ := fixed (k := k) C reg hε short
  have htr := reg.scale
  constructor
  · linarith [mul_le_mul_of_nonneg_left bw htr.le,mul_le_mul_of_nonneg_left low hq.le]
  · have u' := (le_div_iff₀ htr).mp high
    linarith [mul_le_mul_of_nonneg_left fw reg.pos.le,mul_le_mul_of_nonneg_left u' hp.le]

#print axioms ray_scale
#print axioms pixel_width
#print axioms pixel_risk
end
end Passive.Sensor
