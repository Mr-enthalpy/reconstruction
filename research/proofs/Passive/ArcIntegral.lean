import Passive.CircleLaw
import Passive.ArcLimit

namespace Passive.Arc
noncomputable section
open MeasureTheory Real Finset Sensor Principal Quantile Filter Rates
open scoped ComplexConjugate Topology
variable {n d : ℕ} {a b : ℝ}

def segment (a b θ : ℝ) : ℂ := -(point a b θ : ℂ)

theorem segment_diag (ab : a < b) :
    Diagonal law (mat (axes (symmetric (family (d+2) ab 0).cont)))
      (segment a b) (fun i => row d ab 0 i) := by
  let M := family (d+2) ab 0
  let h := symmetric M.cont
  let e := axes h
  have hc : Continuous (segment a b) := by unfold segment point; fun_prop
  refine ⟨fun j k => law_integrable (cont_feature _ hc j k),?_⟩
  intro j k
  have lin (i : Fin (d+2)) (θ : ℝ) :
      feature (mat e) i (segment a b θ) =
        ↑(inner ℝ (M.P (sample ab θ)) (e i)) := by
    change _ = ((inner ℝ (raw _ 0 (point a b θ)) (e i)) : ℂ)
    rw [raw_dot,raw_zero]
    simp [feature,mat,segment,geom]
  change (∫ θ, feature (mat e) j (segment a b θ) *
    conj (feature (mat e) k (segment a b θ)) ∂law) = _
  simp_rw [lin,Complex.conj_ofReal,← Complex.ofReal_mul]
  rw [integral_complex_ofReal,law_avg,← test M.cont (e k) (e j)]
  have act : gram M.cont (e j) = row d ab 0 j • e j := by
    rw [at_index ab 0 j.isLt]
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis (dim _) j
  rw [act,real_inner_smul_right,real_inner_comm,orthonormal_iff_ite.mp e.orthonormal]
  split <;> simp

def initial (n j : ℕ) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb (min_le_right j n))

def ratioInt (a b : ℝ) (n j : ℕ) :=
  mixed law (segment a b) unitCircle (initial n j) /
  mixed law (segment a b) unitCircle (∅ : Finset (Fin n))

theorem equation8 (ab : a < b) (j : ℕ) (hj : j ≤ d+2) :
    (generating (row d ab 0) (d+2)).coeff j =
      ((d+2).choose j : ℝ) * ratioInt a b (d+2) j := by
  have q := (eight (segment_diag (d := d) ab) (circle_diag _) (initial (d+2) j)).2
  have len : (initial (d+2) j).card = j := by simp [initial,min_eq_left hj]
  rw [len] at q
  exact q

theorem shift_integral_limit {d k : ℕ → ℕ} {α B D r : ℝ}
    {ε : ℕ → ℝ} {F : ℝ → ℝ}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i) (hd : ∀ i, k i < d i+2)
    (ha : 0 < α) (hb : α < 1)
    (ratio : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 α))
    (asym : ∀ (j : ℕ → ℕ) (t : ℝ), 0 < t → t < 1 →
      Tendsto (fun i => mass (d i+2) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => log (ratioInt a b (d i+2) (j i))/((d i+2:ℕ):ℝ)^2)
        atTop (𝓝 (-F t)))
    (hc : 0 ≤ B) (trial : ∀ t : ℝ, 0 < t → t < 1 →
      F t ≤ F α + D*(t-α) + B*(t-α)^2)
    (he : ∀ i, 0 ≤ ε i) (er : Rate k ε r) :
    HasDerivAt F D α ∧
    Rate k (fun i => risk 0 (fun _ : Unit => idealCamera (d i+1)) a b (ε i) (k i))
      (min 1 (max (exp (-(D/(2*α)))) r)) :=
  shift_limit lo ab hi hk hp hd ha hb ratio (fun _ => equation8 ab) asym hc trial he er

#print axioms equation8
#print axioms shift_integral_limit
end
end Passive.Arc
