import Passive.RaySchwarz
import Passive.Euclid

namespace Passive.Ray
noncomputable section
open Real Period Leak
variable {d k : ℕ} {I : Type} {r C : ℝ}

def spanRows (x : Fin k → Sensor.Space d) : V k →ₗ[ℝ] Sensor.Space d where
  toFun a := ∑ i, a i • x i
  map_add' := by intro a b;simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro a b;simp [Finset.smul_sum,mul_smul]

def Extension (v : I → V d) (u : I → ℝ) (C : ℝ) :=
  ∀ p : Sensor.Space d, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disk ∧
    (∀ z ∈ disk, ‖f z‖ ≤ C*‖p‖) ∧ ∀ t, f (u t) = ↑(inner ℝ ((Sensor.coords d).symm (v t)) p)

theorem Extension.upper {v : I → V d} {u : I → ℝ} (h : Extension v u C)
    (p : 0 < r) (q : r < 1) (cp : 0 ≤ C) (lower : ∀ t, 1 ≤ len (v t))
    (inside : ∀ t, u t ∈ Set.Icc 0 r) (onto : ∀ x ∈ Set.Ioo 0 r, ∃ t, u t = x) (k : ℕ) :
    width k v ≤ C*((k:ℝ)+1) * exp (-(k:ℝ)*ratio r) := by
  obtain ⟨y,j,s,b⟩ := upper_nodes k p q
  choose t ht using fun i => onto _ (s i)
  let x (i : I) := (Sensor.coords d).symm (v i)
  let A := spanRows (fun i => x (t i))
  have ea (i : Fin k) : A (Pi.single i 1) = x (t i) := by
    simp [A,spanRows,Pi.single_apply,ite_smul]
  refine below ⟨by positivity,(Sensor.coords d).toLinearMap.comp A,fun i => ?_⟩
  have z (w : Sensor.Space d) (hw : Sensor.read A w = 0) :
      |inner ℝ (x i) w| ≤ C*((k:ℝ)+1) * exp (-(k:ℝ)*ratio r)*‖w‖ := by
    obtain ⟨f,l,m,e⟩ := h w
    have o (j : Fin k) (_ : j ∈ Finset.univ) : f (y j) = 0 := by
      have a := (Sensor.read_zero A w).mp hw (Pi.single j 1)
      rw [ea] at a
      rw [← ht j,e,show inner ℝ _ _ = 0 from a,Complex.ofReal_zero]
    have sy (l : Fin k) : |y l| < 1 := by
      rw [abs_of_pos (s l).1]
      exact (s l).2.trans q
    have g := inside i
    have ly : |u i| < 1 := by rw [abs_of_nonneg g.1];exact g.2.trans_lt q
    have a := zeros Finset.univ y j sy l m o ly
    rw [e,Complex.norm_real,Real.norm_eq_abs] at a
    apply a.trans
    exact (mul_le_mul_of_nonneg_right (b _ g)
      (mul_nonneg cp (norm_nonneg w))).trans_eq (by ring)
  obtain ⟨w,l⟩ := (Sensor.residual A (x i) (by positivity :
      0 ≤ C*((k:ℝ)+1) * exp (-(k:ℝ)*ratio r))).mpr z
  refine ⟨w,?_⟩
  have eq : v i - ((Sensor.coords d).toLinearMap.comp A) w = Sensor.coords d (x i-A w) := by
    simp [x]
  rw [eq,Sensor.norm_coords]
  exact l.trans (le_mul_of_one_le_right (by positivity) (lower i))

#print axioms Extension.upper
end
end Passive.Ray
