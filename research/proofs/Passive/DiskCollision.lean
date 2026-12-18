import Passive.DiskSeparation

namespace Passive.DiskWindow
noncomputable section
open Sensor Kernel
variable {a b c t ε : ℝ} {d : ℕ}

def light (d : ℕ) (c t : ℝ) : Space (d+2) :=
  (10/9*(c+t)) • source 0 + (10/9*(1+c*t)) • source (0 : Fin (d+1)).succ

theorem valid (hc : 9/10 ≤ c) (cu : c < 1) (ht : 0 ≤ t) (tu : t ≤ 1/4) (d : ℕ) :
    Valid 0 (light d c t) := by
  have x : 1 ≤ 10/9*(c+t) := by linarith
  have y : 0 ≤ 10/9*(1+c*t) := by nlinarith
  have u : 10/9*(c+t) ≤ 7/5 := by linarith
  have v : 10/9*(1+c*t) ≤ 7/5 := by nlinarith
  refine ⟨fun j => ?_,?_,?_⟩
  · simp only [light,source,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.single_apply,smul_eq_mul]
    split_ifs <;> linarith
  · simpa [light,source,EuclideanSpace.single_apply] using x
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),← real_inner_self_eq_norm_sq]
    simp only [light,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,source,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
    simp
    nlinarith [pow_le_pow_left₀ (zero_le_one.trans x) u 2,pow_le_pow_left₀ y v 2]

theorem single {m n : ℕ} (j : Fin m → Fin n) (i : Fin m) :
    embed j (source i) = source (j i) := by
  simp [embed,source,EuclideanSpace.single_apply,ite_smul]

theorem swap (c a b : ℝ) (d : ℕ) :
    (camera (d+2) c).op a (light d c b) = (camera (d+2) c).op b (light d c a) := by
  simp only [camera,Pencil.op,LinearMap.add_apply,LinearMap.smul_apply,light,
    map_add,map_smul,single]
  have eq : Fin.castSucc (0 : Fin (d+1)).succ = (0 : Fin (d+2)).succ := rfl
  simp only [eq,Fin.castSucc_zero]
  ext
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem blind (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1/4)
    (hc : 9/10 ≤ c) (cu : c < 1) (he : 0 ≤ ε) (d k : ℕ) :
    risk 0 (fun _ : Unit => camera (d+2) c) a b ε k = (b-a)/2 := by
  let C := fun _ : Unit => camera (d+2) c
  have p : (b-a)/2 ∈ radii 0 C a b ε k := prior ab
  refine le_antisymm (risk_le p) (le_csInf ⟨_,p⟩ ?_)
  rintro r ⟨_,A,h⟩
  let y := (camera (d+2) c).op a (light d c b)
  have s : Obs 0 C a b ε y a :=
    exact_obs he ⟨le_rfl,ab⟩ (valid hc cu (lo.trans ab) hi d) ()
  have u : Obs 0 C a b ε y (a+(b-a)) := by
    rw [show a+(b-a) = b by ring,show y = _ from swap c a b d]
    exact exact_obs he ⟨ab,le_rfl⟩ (valid hc cu lo (ab.trans hi) d) ()
  have g := gap h s u rfl
  linarith [le_abs_self (b-a)]

#print axioms valid
#print axioms swap
#print axioms blind
end
end Passive.DiskWindow
