import Passive.SweepClosed
import Passive.NodeEdgeRate

/-! A single readout rule for all integral lengths, including the edge.
The exponent in Long.Q is parametrized by the reciprocal ratio k/d. -/
namespace Passive.Sweep.Band
noncomputable section
open Real Set Nodes
variable (E : Band)

def readout (k d : ℕ) : Fin k → ℝ :=
  if h : 0 < k ∧ k < d then
    let s := Classical.choice (E.match_exists (k := k) (m := d-k) h.1 (Nat.sub_pos_of_lt h.2))
    mid (E.μ s.arc) k
  else cheb E.a E.b k

theorem readout_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (s : E.Match k m) :
    E.readout k (k+m) = mid (E.μ s.arc) k := by
  have h : 0 < k ∧ k < k+m := by omega
  rw [readout,dif_pos h]
  have e : ∀ j (u : 0 < j), j = m →
      mid (E.μ (Classical.choice (E.match_exists hk u)).arc) k = mid (E.μ s.arc) k := by
    rintro j u rfl
    rw [((Classical.choice (E.match_exists hk u)).determined s hk u).1]
  exact e (k+m-k) (by omega) (by omega)

theorem theorem16 {L : ℝ} (hL : 1 ≤ L) :
    ∃ p : ℕ, 0 < p ∧ ∀ k d : ℕ, 0 < k → k ≤ d → (d:ℝ) ≤ L*k →
      let R := exp (-(k:ℝ)*Long.Q E.a E.b ((k:ℝ)/d))
      let P := ((k:ℝ)+1)^p
      R/P ≤ best (Icc E.a E.b) k (d+1) ∧
      best (Icc E.a E.b) k (d+1) ≤ fixed (Icc E.a E.b) (d+1) (E.readout k d) ∧
      fixed (Icc E.a E.b) (d+1) (E.readout k d) ≤ P*R := by
  obtain ⟨p,h⟩ := E.positive_mass hL
  refine ⟨p+2,by omega,?_⟩
  intro k d hk kd cap
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have b : 1 ≤ (k:ℝ)+1 := by linarith
  have l : 1 ≤ ((k:ℝ)+1)^(p+2) := one_le_pow₀ b
  dsimp only
  rcases kd.eq_or_lt with rfl | g
  · rw [readout,dif_neg (by omega : ¬ (0 < k ∧ k < k)),div_self (by positivity : (k:ℝ) ≠ 0)]
    obtain ⟨r,e,f⟩ := theorem16_edge E.lo E.ab hk
    refine ⟨(div_le_self (exp_pos _).le l).trans r,e.le,
      f.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
    have j : √((k:ℝ)+1) ≤ k+1 := by
      rw [sqrt_le_iff]
      constructor <;> nlinarith
    exact (mul_le_mul (by linarith : (2:ℝ) ≤ k+1) j (sqrt_nonneg _) (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ b (by omega))
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le kd
    have hm : 0 < m := by omega
    obtain ⟨s⟩ := E.match_exists hk hm
    rw [Nat.cast_add] at cap
    rw [E.readout_eq hk hm s,show k+m+1=k+1+m by omega]
    obtain ⟨r,e,f⟩ := h s hk hm cap
    have q : ((k:ℝ)+1)^p ≤ ((k:ℝ)+1)^(p+2) := pow_le_pow_right₀ b (by omega)
    exact ⟨(div_le_div_of_nonneg_left (exp_pos _).le (by positivity) q).trans r,
      e,f.trans (mul_le_mul_of_nonneg_right q (exp_pos _).le)⟩

#print axioms readout_eq
#print axioms theorem16
end
end Passive.Sweep.Band
