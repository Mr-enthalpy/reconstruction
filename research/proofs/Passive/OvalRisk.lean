import Passive.OvalRegular

namespace Passive.Ellipse.Family
noncomputable section
open Sensor Leak Kernel Filter Topology Real Rates
variable {e ε q r : ℝ} (F : Family) (h : e ∈ Set.Icc (0:ℝ) (1/64))

def reading (e : ℝ) (d k : ℕ) (ε : ℝ) :=
  risk 0 (fun _ : Unit => camera d e F.l) F.a F.b ε k

def scaledRatio (t : Ratios F.a F.b) : (F.segment h).X :=
  ⟨flux e F.l t, mul_le_mul_of_nonneg_left t.property.1 (by nlinarith [mul_nonneg F.p h.1]),
    mul_le_mul_of_nonneg_left t.property.2 (by nlinarith [mul_nonneg F.p h.1])⟩

theorem onto : Function.Surjective (F.scaledRatio h) := by
  intro s
  have p : 0 < 1+F.l*e := by linarith [mul_nonneg F.p h.1]
  have a : F.a ≤ s.val/(1+F.l*e) := by
    rw [le_div_iff₀ p,mul_comm]
    exact s.property.1
  have b : s.val/(1+F.l*e) ≤ F.b := by
    rw [div_le_iff₀ p,mul_comm]
    exact s.property.2
  refine ⟨⟨_,a,b⟩,Subtype.ext ?_⟩
  exact mul_div_cancel₀ s.val p.ne'

theorem same_width (d k : ℕ) :
    width k (Sensor.curve (F.unitRay d e)) = (F.segment h).normalWidth k (d+2) := by
  let v := fun s : (F.segment h).X => ray (d+2) e (-s.val)
  have a : width k (fun t => v (F.scaledRatio h t)) = width k v := by
    unfold width
    congr 1
    ext z
    constructor
    · rintro ⟨p,A,g⟩
      refine ⟨p,A,fun s => ?_⟩
      obtain ⟨t,rfl⟩ := F.onto h s
      exact g t
    · rintro ⟨p,A,g⟩
      exact ⟨p,A,fun t => g (F.scaledRatio h t)⟩
  refine Eq.trans ?_ a
  symm
  apply ray_scale
  · intro t
    refine ⟨(‖Arc.raw (d+2) e (flux e F.l t)‖)⁻¹,?_⟩
    simp only [Sensor.curve,unitRay,map_smul]
    rfl
  · intro t z
    have b := (coords (d+2)).injective (z.trans (map_zero _).symm)
    have u := (F.regular h d).unit t
    rw [b,norm_zero] at u
    exact zero_ne_one u

theorem finite (d k : ℕ) (p : 0 ≤ ε) :
    let S := min (F.b-F.a) ((F.segment h).normalWidth k (d+2)+ε)
    (F.b-F.a)/8*S/6 ≤ F.reading e d k ε ∧ F.reading e d k ε ≤ 4*2*S/((F.b-F.a)/8) := by
  have j := fixed (k := k) _ (F.regular h d) p (by linarith [F.lo,F.hi])
  rw [F.same_width h] at j
  exact j

include h in
theorem reading_pos {d k : ℕ} (hd : k < d+2) (p : 0 ≤ ε) : 0 < F.reading e d k ε := by
  apply lt_of_lt_of_le _ (F.finite h d k p).1
  have a := sub_pos.mpr F.ab
  have b := (F.segment h).normal_pos hd
  positivity

variable {k d : ℕ → ℕ} {noise : ℕ → ℝ}

theorem transfer (hk : Tendsto k atTop atTop)
    (w : Rate k (fun i => (F.segment h).normalWidth (k i) (d i+2)) q)
    (p : ∀ i, 0 ≤ noise i) (g : Rate k noise r) :
    Rate k (fun i => F.reading e (d i) (k i) (noise i)) (min 1 (max q r)) := by
  have a : Rate k (fun i => width (k i) (Sensor.curve (F.unitRay (d i) e))) q := by
    simp_rw [F.same_width h]
    exact w
  exact fixed_rate hk F.ab (by linarith [F.lo,F.hi]) (fun i => F.regular h (d i)) a g p

include h in
theorem plateau_reading (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (j : Segment.plateauWindow d k)
    (p : ∀ i, 0 ≤ noise i) (g : Rate k noise r) :
    Rate k (fun i => F.reading e (d i) (k i) (noise i)) (min 1 (max (exp (-F.value e)) r)) := by
  rw [value,dif_pos h]
  exact F.transfer h hk ((F.segment h).plateau_normal hk hp hd j) p g

#print axioms same_width
#print axioms finite
#print axioms reading_pos
#print axioms plateau_reading
end
end Passive.Ellipse.Family
