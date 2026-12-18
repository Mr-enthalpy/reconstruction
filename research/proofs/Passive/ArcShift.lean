import Passive.ArcRay
import Passive.PixelRisk

/-! From the arcsine covariance of the signed monomials to the actual
nonnegative single-shift experiment. No width hypothesis in the result. -/
namespace Passive.Arc
noncomputable section
open Sensor Principal Leak Real
variable {a b ε : ℝ} {d k : ℕ}

def row (d : ℕ) (ab : a < b) (η : ℝ) (j : ℕ) : ℝ :=
  values (symmetric (family (d+2) ab η).cont)
    ⟨min j (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem row_pos (d : ℕ) (ab : a < b) (η : ℝ) (j : ℕ) : 0 < row d ab η j :=
  positive ab η (Nat.lt_succ_of_le (min_le_right j (d+1)))

theorem sorted (d : ℕ) (ab : a < b) (η : ℝ) : Antitone (row d ab η) := by
  intro i j h
  exact (symmetric (family (d+2) ab η).cont).eigenvalues_antitone (dim _)
    (show (⟨min i (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (d+2)) ≤
      ⟨min j (d+1),Nat.lt_succ_of_le (min_le_right ..)⟩ from min_le_min_right _ h)

theorem at_index (ab : a < b) (η : ℝ) (hk : k < d+2) :
    row d ab η k = (family (d+2) ab η).eigen hk := by
  unfold row Model.eigen
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ hk))

theorem prepared (d : ℕ) (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4) :
    ∃ N : Ratios a b → Space (d+2),
      Regular 0 (idealCamera (d+1)) N ((b-a)/8) 2 := by
  apply regular_shift lo hi
  · intro t x
    simp only [sub_self,LinearMap.zero_apply,norm_zero]
    positivity
  · intro x
    simp only [sub_self,LinearMap.zero_apply,norm_zero]
    positivity
  all_goals linarith

theorem size (lo : 0 ≤ a) (hi : b ≤ 1/4) (t : Ratios a b) :
    1 ≤ ‖geom (d+2) t‖ ∧ ‖geom (d+2) t‖ ≤ 2 := by
  constructor
  · have h := PiLp.norm_apply_le (geom (d+2) t) 0
    simpa [geom] using h
  · nlinarith [geom_sq (lo.trans t.property.1) (t.property.2.trans hi) (d+2)]

theorem same {τ M : ℝ} {N : Ratios a b → Space (d+2)}
    (lo : 0 ≤ a) (hi : b ≤ 1/4)
    (reg : Regular 0 (idealCamera (d+1)) N τ M) :
    width k (curve N) = width k (fun t : Ratios a b => coords (d+2) (geom (d+2) t)) := by
  apply ray_scale
  · intro t
    let w := geom (d+2) t
    let v := offLine w (N t)
    have off : inner ℝ (N t) v = 0 := off_normal _ _ (reg.unit t)
    obtain ⟨B,_,solve⟩ := reg.inverse t
    have z : inner ℝ w v = 0 := by
      have e := geom_zero t.val (B v)
      rw [solve _ off] at e
      exact e
    have e : inner ℝ v v = 0 := (off_eq w (N t) v off).trans z
    have q : w = (inner ℝ (N t) w) • N t := sub_eq_zero.mp (inner_self_eq_zero.mp e)
    refine ⟨inner ℝ (N t) w,?_⟩
    change coords (d+2) w = _ • coords (d+2) (N t)
    rw [← map_smul,← q]
  · intro t e
    have p := (size (d := d) lo hi t).1
    rw [← norm_coords,e] at p
    norm_num [len,E] at p

theorem shift_width {τ M : ℝ} {N : Ratios a b → Space (d+2)}
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (reg : Regular 0 (idealCamera (d+1)) N τ M) (hk : k < d+2) :
    √(row d ab 0 k)/2 ≤ width k (curve N) ∧
    width k (curve N) ≤ √(2*((d+2:ℕ):ℝ)-1)*√(row d ab 0 k) := by
  have eq := (family (d+2) ab 0).scaled hk (fun t => ‖(family (d+2) ab 0).P t‖)
    one_pos (by norm_num : (0:ℝ) < 2) (fun t => by
      change 1 ≤ ‖raw (d+2) 0 t‖ ∧ ‖raw (d+2) 0 t‖ ≤ 2
      rw [raw_zero]
      exact size lo hi t)
  rw [relative,div_one] at eq
  rw [at_index ab 0 hk, same lo hi reg]
  simpa only [family,raw_zero] using eq

theorem finite_risk (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1/4)
    (hk : k < d+2) (he : 0 ≤ ε) :
    let J := risk 0 (fun _ : Unit => idealCamera (d+1)) a b ε k
    let L := √(row d ab 0 k)
    (b-a)/8 * min (b-a) (L/2+ε)/6 ≤ J ∧
      J ≤ 4*2*min (b-a) (√(2*((d+2:ℕ):ℝ)-1)*L+ε)/((b-a)/8) := by
  obtain ⟨N,reg⟩ := prepared d lo ab hi
  have w := shift_width lo ab hi reg hk
  have z := fixed (k := k) _ reg he (by linarith)
  have h := reg.scale
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (add_le_add_right w.1 _)) h.le) (by norm_num)) z.1
  · exact z.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (add_le_add_right w.2 _)) (by norm_num)) h.le)

#print axioms row_pos
#print axioms sorted
#print axioms shift_width
#print axioms finite_risk
end
end Passive.Arc
