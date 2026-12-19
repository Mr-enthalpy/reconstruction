import Passive.SweepOuter

namespace Passive.Sweep
noncomputable section
open Real Arc
variable {t u x : ℝ}

theorem gap_identity {R r h A B H : ℝ} (a : 1 ≤ R) (p : 0 < h) (l : h < 1)
    (q : R*h < 1) (hr : r < 1) (m : 0 < A) (n : 0 < B) (c : 0 < H)
    (d : A*(1-h^2) = B*(1-(R*h)^2))
    (e : 1-r*shrink h = (1-r)*(1+R*h)/(1+h)) :
    log A + ((R-1)*log (H/shrink h) - 2*log (1-r*shrink h)) =
    log B + ((R-1)*log H - 2*log (1-r)) - gap R h := by
  have z : 0 < R := by linarith
  have b : 0 < 1-r := by linarith
  have j : 0 < 1-h := by linarith
  have k : 0 < 1-R*h := by linarith
  rw [show 1-h^2 = (1+h)*(1-h) by ring,
    show 1-(R*h)^2 = (1+R*h)*(1-R*h) by ring] at d
  have v := congrArg log d
  rw [log_mul m.ne' (by positivity),log_mul n.ne' (by positivity),
    log_mul (by positivity) j.ne',log_mul (by positivity) k.ne'] at v
  rw [gap,jump,jump,e,log_div c.ne' (shrink_range p l).1.ne',log_div (by positivity) (by positivity),
    log_mul b.ne' (by positivity),shrink,
    log_div j.ne' (by positivity)]
  linear_combination v

def base (u t : ℝ) :=
  log (distSq t u) + ((weight u t-1)*log ((u+1)/4) - 2*log (1-radial u t))

theorem exterior_gap (ht : 0 ≤ t) (hi : t ≤ 1/4) (l : -1 < u) (g : u < x) (hx : x ≤ 1) :
    log (distSq t x) + ((weight u t-1)*log ((u+1)/4/shrink (depth u x)) -
      2*log (1-radial u t*shrink (depth u x))) =
    base u t - gap (weight u t) (depth u x) := by
  have hu := g.le.trans hx
  have h := (range_weight ht hi (⟨u,l.le,hu⟩ : Param)).1
  obtain ⟨a,b,_⟩ := depth_range l g
  exact gap_identity h a b (depth_limit ht hi l g hx) (radial_bound ht hi l.le hu).2
    (dist_pos ht hi hx) (dist_pos ht hi hu) (by linarith : 0 < (u+1)/4)
    (depth_dist ht hi l g hx) (radial_fraction ht hi hu a.le)

#print axioms exterior_gap
end
end Passive.Sweep
