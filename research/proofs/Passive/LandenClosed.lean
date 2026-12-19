import Passive.LandenRatio
import Passive.GaussAngle
import Passive.OvalFamily

namespace Passive
noncomputable section
open Real MeasureTheory Set

namespace Period

theorem K_pos {k : ℝ} (lo : 0 ≤ k) (hi : k < 1) :
    0 < K k ∧ IntegrableOn (fun t => (√(1-k^2*sin t^2))⁻¹) arc := by
  have u : 0 < 1-k^2 := by nlinarith
  have r := sq_sqrt u.le
  have b : √(1-k^2) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have p : 0 < K k := by
    rw [K_eq (show k^2+√(1-k^2)^2 = 1 by linarith)]
    exact (by linarith [pi_pos] : 0 < π/2).trans_le (P_bounds (sqrt_pos.mpr u) b).1
  refine ⟨p,?_⟩
  by_contra h
  exact p.ne' (integral_undef h)

def closedValue (D : ℝ) := π*K (exp (-2*D))/K (√(1-exp (-4*D)))

end Period

namespace Ellipse
open Period

def rapidity (x : ℝ) := log (Rim.cayley x)/2

namespace Rim
variable (I : Rim)

theorem modulus_eq :
    exp (-2*(rapidity I.b-rapidity I.a)) = Period.comp I.R := by
  have a : Box I.a := ⟨I.lo,I.ab.le.trans I.hi⟩
  have b : Box I.b := ⟨I.lo.trans I.ab.le,I.hi⟩
  have p : 0 < cayley I.a := zero_lt_one.trans_le (cayley_one a)
  have q : 0 < cayley I.b := zero_lt_one.trans_le (cayley_one b)
  rw [rapidity,rapidity,show -2*(log (cayley I.b)/2-log (cayley I.a)/2) =
      -(log (cayley I.b)-log (cayley I.a)) by ring,
    ← log_div q.ne' p.ne',← cayley_radius a b I.ab.le,exp_neg,← show I.R = radius I.a I.b from rfl,exp_log
      (zero_lt_one.trans_le (cayley_one ⟨I.pos.le,I.half⟩) : 0 < cayley I.R)]
  rw [cayley,inv_div,Period.comp]

theorem elliptic :
    I.V = π*Period.K (cayley I.a/cayley I.b)/Period.K (√(1-(cayley I.a/cayley I.b)^2)) := by
  have p := I.pos
  have q : I.R < 1 := by linarith [I.half]
  have u := dual p
  have m : cayley I.a/cayley I.b = Period.comp I.R := by
    rw [← inv_div,← cayley_radius ⟨I.lo,I.ab.le.trans I.hi⟩ ⟨I.lo.trans I.ab.le,I.hi⟩
      I.ab.le,cayley,inv_div]
    rfl
  rw [m,show 1-Period.comp I.R^2 = cross I.R^2 by linarith,sqrt_sq (cross_bounds p q).1.le,
    K_eq (show Period.comp I.R^2+cross I.R^2 = 1 by linarith),K_eq u]
  exact I.ratio_eq

theorem closed : I.V = closedValue (rapidity I.b-rapidity I.a) := by
  let D := rapidity I.b-rapidity I.a
  have v : exp (-2*D) = cayley I.a/cayley I.b := by
    unfold D
    rw [I.modulus_eq,← inv_div,
      ← cayley_radius ⟨I.lo,I.ab.le.trans I.hi⟩ ⟨I.lo.trans I.ab.le,I.hi⟩ I.ab.le,cayley,inv_div]
    rfl
  have g : exp (-4*D) = (exp (-2*D))^2 := by rw [sq,← exp_add]; congr 1; ring
  change I.V = π*Period.K (exp (-2*D))/Period.K (√(1-exp (-4*D)))
  rw [g,v,I.elliptic]

#print axioms elliptic
end Rim

theorem Family.equation30 (F : Family) {e : ℝ} (p : e ∈ Icc (0:ℝ) (1/64)) :
    |F.value e-closedValue (rapidity (image e F.l F.b)-rapidity (image e F.l F.a))|
      ≤ 3649*e^3 := by
  have h := F.approximation p
  rw [(F.moved p).closed] at h
  exact h

#print axioms Period.K_pos
#print axioms Family.equation30
end Ellipse
end
end Passive
