import Passive.OvalCamera

namespace Passive.Ellipse.Triple
noncomputable section
open Sensor Real Finset
variable {d : ℕ} {e f u v l r t s : ℝ}

def triple (d : ℕ) (a b c : ℝ) : Space (d+3) :=
  WithLp.toLp 2 (Fin.cons a (Fin.cons b (Fin.cons c 0)))

theorem legal {a b c : ℝ} (ha : 1 ≤ a) (ma : a ≤ 4/3)
    (hb : 0 ≤ b) (mb : b ≤ 1/2) (hc : 0 ≤ c) (mc : c ≤ 6/5) :
    Valid 0 (triple d a b c) := by
  refine ⟨?_,by simpa [triple] using ha,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [triple]; linarith
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [triple] using hb
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [triple] using hc
    · simp [triple]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ,triple]
    nlinarith

def scene (d : ℕ) (e f v r : ℝ) :=
  (1+e) • triple d (9/8*(1+f+v*r)) (9/8*(r+v)) (9/8)

theorem admissible (a : e ∈ Set.Icc (0:ℝ) (1/64)) (b : f ∈ Set.Icc (0:ℝ) (1/64))
    (lv : 0 ≤ v) (hv : v ≤ 65/256) (q : -1/4 ≤ r) (p : r ≤ 1/8) (z : 0 ≤ r+v) :
    Valid 0 (scene d e f v r) := by
  have mv : -1/15 ≤ v*r := by nlinarith [mul_le_mul_of_nonneg_left q lv]
  have nv : v*r ≤ 1/30 := by nlinarith [mul_le_mul_of_nonneg_left p lv]
  have j (x y w : ℝ) : (1+e) • triple d x y w =
      triple d ((1+e)*x) ((1+e)*y) ((1+e)*w) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [triple]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [triple]
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [triple]
  rw [scene,j]
  obtain ⟨ae,be⟩ := a
  obtain ⟨af,bf⟩ := b
  apply legal
  · nlinarith [mul_nonneg ae (by linarith : 0 ≤ 1+f+v*r)]
  · nlinarith [mul_le_mul_of_nonneg_right be (by linarith : 0 ≤ 1+f+v*r)]
  · exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) z)
  · nlinarith [mul_le_mul_of_nonneg_right be z]
  · positivity
  · linarith

theorem projection (w : Space (d+4)) (e l t a b c : ℝ) (he : 0 < 1+e) :
    inner ℝ w ((camera (d+2) e l).op t ((1+e) • triple d a b c)) =
      (flux e l t*a+e*b)*w 0+(a+flux e l t*b+e*c)*w 1+
      (b+flux e l t*c)*w 2+c*w (Fin.succ 2) := by
  rw [map_smul,equation23,smul_inv_smul₀ he.ne']
  simp only [inner_add_right,real_inner_smul_right,leftPath,LinearMap.comp_apply,embed_dot]
  simp [Fin.sum_univ_succ,triple,discard]
  ring

theorem equal (d : ℕ) (he : 0 < 1+e) (hf : 0 < 1+f)
    (g : flux e l t-flux f l s = (f-e)*r) :
    (camera (d+2) e l).op t (scene d e f (flux f l s) r) =
      (camera (d+2) f l).op s (scene d f e (flux e l t) r) := by
  apply ext_inner_left ℝ
  intro w
  rw [scene,scene,projection _ _ _ _ _ _ _ he,projection _ _ _ _ _ _ _ hf]
  linarith [congrArg (fun z => z*w 0) g]

#print axioms admissible
#print axioms projection
#print axioms equal
end
end Passive.Ellipse.Triple
