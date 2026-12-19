import Passive.SweepInverse

namespace Passive.Sweep
noncomputable section
open MeasureTheory Real

structure Profile where
  val : Phase → ℝ
  cont : Continuous val
  pos : ∀ x, 0 ≤ val x
  mass : (∫ x, val x ∂angles) = 1

namespace Band
variable (E : Band) (u : Param)

def line : Profile where
  val x := E.p (u,x)
  cont := by fun_prop
  pos _ := E.pos _
  mass := E.stationary.1 _

def q (y : Phase) := ∫ x, E.retained ((u,x),y) * E.p (u,x) ∂angles

theorem q_cont : Continuous (E.q u) := by
  have c := E.retained_cont
  apply cont angles (fun y x => E.retained ((u,x),y) * E.p (u,x))
  unfold Function.uncurry
  fun_prop

theorem q_mass : (∫ y, E.q u y ∂angles) = 1 := by
  have c := E.retained_cont
  let f := fun y x => E.retained ((u,x),y) * E.p (u,x)
  have cf : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    cf.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ y, ∫ x, f y x ∂angles ∂angles) = 1
  rw [integral_integral_swap i]
  simp only [f,integral_mul_const,E.retained_mass,one_mul]
  exact E.stationary.1 u

def outer : Profile where
  val := E.q u
  cont := E.q_cont u
  pos _ := integral_nonneg fun _ => mul_nonneg (E.retained_pos _).le (E.pos _)
  mass := E.q_mass u

theorem return_line (z : Phase) :
    (E.line u).val z = ∫ y, (E.outer u).val y * E.β (y,z) ∂angles := by
  have c := E.retained_cont
  have b := E.cβ
  let f := fun x y => E.retained ((u,x),y) * E.β (y,z) * E.p (u,x)
  have cf : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have i : Integrable (Function.uncurry f) (angles.prod angles) :=
    cf.integrable_of_hasCompactSupport (.of_compactSpace _)
  change E.p (u,z) = ∫ y, E.q u y * E.β (y,z) ∂angles
  rw [E.stationary.2]
  refine Eq.trans ?_ ((integral_integral_swap i).trans ?_)
  · simp only [f,integral_mul_const]; rfl
  · simp only [q,f,mul_right_comm (E.retained _) (E.β _),integral_mul_const]

theorem cap (y : Phase) : E.q u y ≤ E.ratio u := by
  have c := E.retained_cont
  have r := E.cR
  unfold q ratio
  apply integral_mono (int _ (by fun_prop)) (int _ (by fun_prop))
  intro x
  exact mul_le_mul_of_nonneg_right (sub_le_self _
    (positive (E.t_lo x) (E.t_hi x) u.property.2 (cos_le_one y.val)).1) (E.pos _)

theorem saturated (y : Phase) (h : u.val ≤ cos y.val) : E.q u y = E.ratio u := by
  unfold q ratio retained kept free edge R
  simp [max_eq_right (sub_nonpos.mpr h)]

structure Match (k m : ℕ) where
  arc : Param
  rest : Profile
  balance : ∀ y, m * rest.val y + k * E.q arc y = (k:ℝ) + m
  support : ∀ y, arc ≠ rightEnd → arc.val ≤ cos y.val → rest.val y = 0

theorem match_exists {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Nonempty (E.Match k m) := by
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  have M : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨v,h,s⟩ := E.pick (ρ := (k+m:ℝ)/k) (by rw [le_div_iff₀ K]; linarith)
  let f := fun y => ((k+m:ℝ)-k*E.q v y)/m
  have c := E.q_cont v
  have p (y) : 0 ≤ f y := div_nonneg (sub_nonneg.mpr (by
    rw [mul_comm]; exact (le_div_iff₀ K).mp ((E.cap v y).trans h))) M.le
  have e : (∫ y, f y ∂angles) = 1 := by
    unfold f
    rw [integral_div,integral_sub (integrable_const _) (int _ (by fun_prop)),
      integral_const_mul,E.q_mass]
    simp [M.ne']
  refine ⟨⟨v,⟨f,by unfold f; fun_prop,p,e⟩,?_,?_⟩⟩
  · intro y
    change m*f y + _ = _
    unfold f
    field_simp
    ring
  · intro y n l
    change f y = 0
    unfold f
    rw [E.saturated v y l,s.resolve_right n]
    field_simp
    ring

#print axioms return_line
#print axioms match_exists
end Band
end
end Passive.Sweep
