import Passive.OvalCrossing
import Passive.PixelLimit

/-! Point sampling and integration for the same satellite and flux. -/
namespace Passive.Ellipse.Family
noncomputable section
open Sensor Filter Topology Real Quantile Rates Leak Kernel
variable (F : Family) {e t : ℝ} (h : e ∈ Set.Icc (0:ℝ) (1/64))
  {d k : ℕ → ℕ}

def pixelArg (e : ℝ) (t : Ratios F.a F.b) := -flux e F.l t

theorem point_width (d k : ℕ) :
    width k (fun t => ray (d+2) e (F.pixelArg e t)) = (F.segment h).normalWidth k (d+2) := by
  unfold Segment.normalWidth width
  congr 1
  ext z
  constructor
  · rintro ⟨p,A,g⟩
    refine ⟨p,A,fun s => ?_⟩
    obtain ⟨t,rfl⟩ := F.onto h s
    exact g t
  · rintro ⟨p,A,g⟩
    exact ⟨p,A,fun t => g (F.scaledRatio h t)⟩

variable (hk : Tendsto k atTop atTop) (hp : ∀ i, 0 < k i)
    (hd : ∀ i, k i < d i+2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (r : Tendsto (fun i => mass (d i+2) (k i)) atTop (𝓝 t))
include hk hp hd ht r

theorem point_profile :
    Rate k (fun i => width (k i) (fun x => ray (d i+2) e (F.pixelArg e x)))
      (exp (-F.profile h t)) := by
  simp_rw [F.point_width h]
  unfold profile
  split_ifs with u w
  · rw [value,dif_pos h]
    apply (F.segment h).plateau_normal hk hp hd
    rcases ht.1.eq_or_lt with a|a
    · subst t
      left
      filter_upwards [Long.longer hp hk r (by decide : 0 < 2) (by positivity)] with i j
      exact Nat.le_of_add_le_add_right j
    · exact Or.inr ⟨_,a,u,r⟩
  · subst t
    rw [F.short_formula h]
    exact (F.segment h).edge_width hk hp hd r
  · exact (F.segment h).interior_width hk hp hd (by linarith) (lt_of_le_of_ne ht.2 w) r

variable {l u c : ℝ}
  {D : ∀ i, V (d i+2) →ₗ[ℝ] V (d i+2)} {v : ∀ i, V (d i+2)}
  (hl : 0 < l) (hu : 0 < u) (bd : ∀ i, Bounds (D i) l u)
  (hc : 0 ≤ c) (ct : c < 1)
  (safe : ∀ i, e^2 * E (v i) ≤ c^2 * (1-e^2))
include hl hu bd hc ct safe

theorem integrated_profile :
    Rate k (fun i => width (k i) (fun x =>
        D i (Leak.T e (v i) (ray (d i+2) e (F.pixelArg e x))))) (exp (-F.profile h t)) :=
  width_rate hk D v (fun _ => F.pixelArg e) hl hu bd (by nlinarith [h.1,h.2])
    hc ct safe (F.point_profile h hk hp hd ht r)

theorem equation42_risk {τ M q : ℝ} {ε : ℕ → ℝ}
    {C : ∀ i, Camera (d i+1) (d i+2)} {o : ∀ i, Fin (d i+1)}
    {N : ∀ i, Ratios F.a F.b → Space (d i+2)} {g : ℕ → ℤ → ℝ}
    (reg : ∀ i, Regular (o i) (C i) (N i) τ M)
    (cols : ∀ i, WindowColumns (C i) e (g i) (F.pixelArg e))
    (dual : ∀ i, Dual (g i) (D i)) (sp : ∀ i, Spill (g i) (v i))
    (er : Rate k ε q) (he : ∀ i, 0 ≤ ε i) :
    Rate k (fun i => risk (o i) (fun _ : Unit => C i) F.a F.b (ε i) (k i))
      (min 1 (max (exp (-F.profile h t)) q)) :=
  pixel_limit hk (by linarith [F.lo,F.hi]) reg cols (fun _ => by omega) dual sp
    hl hu bd (by nlinarith [h.1,h.2]) hc ct safe (F.point_profile h hk hp hd ht r) er he

#print axioms point_width
#print axioms point_profile
#print axioms integrated_profile
#print axioms equation42_risk
end
end Passive.Ellipse.Family
