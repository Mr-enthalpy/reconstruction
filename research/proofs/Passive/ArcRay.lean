import Passive.Arcsine
import Passive.TopMode
import Passive.Shift

/-! Signed normal rays of a two-order passive camera. -/
namespace Passive.Arc
noncomputable section
open Real Finset Sensor Principal Cosine Boundary
variable {n k : ℕ} {a b : ℝ}

def raw (n : ℕ) (η t : ℝ) : Space n :=
  WithLp.toLp 2 (fun j => p η (-t) (j.val+1))

theorem raw_zero (n : ℕ) (t : ℝ) : raw n 0 t = geom n t := by
  have e : ∀ j : ℕ, p (0:ℝ) (-t) (j+1) = (-t)^j := by
    intro j
    induction j with
    | zero => simp [p]
    | succ j ih => rw [p,ih,zero_mul,sub_zero,pow_succ']
  ext j
  exact e j.val

theorem coord (a b η : ℝ) (j : Fin n) :
    Series (j.val+1) (fun θ => raw n η (point a b θ) j) := by
  change Series _ (fun θ => p η (-(point a b θ)) (j.val+1))
  simp_rw [point,neg_add,← neg_mul]
  exact recurrence _ _ _ _

theorem coord_top (a b η : ℝ) (j : Fin n) :
    moment j.val (fun θ => raw n η (point a b θ) j) = (-((b-a)/2)/2)^j.val := by
  change moment j.val (fun θ => p η (-(point a b θ)) (j.val+1)) = _
  simp_rw [point,neg_add,← neg_mul]
  exact top _ _ _ _

theorem raw_dot (η t : ℝ) (v : Space n) :
    inner ℝ (raw n η t) v = ∑ i : Fin n, v i * raw n η t i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

def family (n : ℕ) (ab : a < b) (η : ℝ) : Model n a b where
  ab := ab
  P t := raw n η t
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi (fun j => (coord a b η j).cont)
  series v := by
    simp_rw [raw_dot]
    exact Series.sum univ (fun i θ => v i * raw n η (point a b θ) i)
      (fun i _ => .mul _ ((coord a b η i).mono i.isLt))

theorem detects (ab : a < b) (η : ℝ) (v : Space n)
    (hv : ∀ t, inner ℝ ((family n ab η).P t) v = 0) : v = 0 := by
  by_contra hn
  let s := univ.filter (fun j : Fin n => v j ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hn
    ext i
    by_contra hi
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,mx⟩ := exists_max_image s Fin.val hs
  have eq (θ : ℝ) : ∑ i : Fin n, (v i * (wave j.val θ * raw n η (point a b θ) i)) = 0 := by
    simp_rw [mul_left_comm (v _) (wave _ _)]
    rw [← mul_sum,← raw_dot]
    have e : inner ℝ (raw n η (point a b θ)) v = 0 := hv (sample ab θ)
    rw [e,mul_zero]
  let F := fun (i : Fin n) (θ : ℝ) => v i * (wave j.val θ * raw n η (point a b θ) i)
  have q := avg_sum univ F (by
    intro i _
    have t := (coord a b η i).cont
    unfold F wave
    fun_prop)
  have z : avg (fun θ => ∑ i, F i θ) = 0 := by
    unfold F
    simp_rw [eq,avg_const]
  rw [z,sum_eq_single_of_mem j (mem_univ _) (by
    intro i _ ne
    change avg (fun θ => v i * _) = 0
    rw [avg_mul]
    by_cases hi : v i = 0
    · rw [hi,zero_mul]
    have hlt : i.val < j.val :=
      lt_of_le_of_ne (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩)) (fun e => ne (Fin.ext e))
    exact mul_eq_zero_of_right _ (vanish (coord a b η i) hlt))] at q
  have nz : -((b-a)/2)/2 ≠ 0 := by linarith
  have off := (mem_filter.mp hj).2
  unfold F at q
  rw [avg_mul] at q
  have cert : moment j.val (fun θ => raw n η (point a b θ) j) ≠ 0 := by
    rw [coord_top]
    exact pow_ne_zero _ nz
  exact (mul_ne_zero off cert) q.symm

theorem positive (ab : a < b) (η : ℝ) (hk : k < n) : 0 < (family n ab η).eigen hk := by
  let M := family n ab η
  let h := symmetric M.cont
  let j : Fin n := ⟨k,hk⟩
  let v := axes h j
  have un : ‖v‖ = 1 := (axes h).orthonormal.1 j
  have ev : gram M.cont v = M.eigen hk • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.apply_eigenvectorBasis (dim n) j
  have g : inner ℝ v (gram M.cont v) = M.eigen hk := by
    rw [ev,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  by_contra! bad
  have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hz : v = 0 := by
    apply detects ab η
    intro t
    have w := M.eval (by omega) v t
    rw [g] at w
    exact sq_eq_zero_iff.mp (le_antisymm
      (w.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) bad)) (sq_nonneg _))
  rw [hz,norm_zero] at un
  exact zero_ne_one un

#print axioms raw_zero
#print axioms detects
#print axioms positive
end
end Passive.Arc
