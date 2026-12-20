import Passive.Toeplitz.ToeplitzInner

namespace Passive.Toeplitz
noncomputable section
open Real Ray Set
variable {G : Gauge} {H : Chart G} {k : ℕ}

structure Buffer (H : Chart G) where
  K : ℝ
  η : ℝ
  c : ℝ
  kp : 0 < K
  ep : 0 < η
  cp : 0 < c
  ext : H.b+η ≤ H.c
  lip : ∀ u ∈ Icc H.b (H.b+η), H.y u-H.r ≤ K*(u-H.b)
  small : c ≤ 1/4
  margin : c*(1+2*G.R*G.P) < H.δ
  near : c*(2*H.b) ≤ η
  drift : c*(4*K*H.b) ≤ H.r*(1-H.r)

theorem Chart.buffer (H : Chart G) : Nonempty (Buffer H) := by
  obtain ⟨K,η,k,e,l,h⟩ := H.endpoint
  have b := H.pb
  have r := H.rp
  have t := sub_pos.mpr H.rq
  have d := H.dp
  have u := G.rp
  have v := G.pp
  let c := min (min (1/4) (H.δ/(1+2*G.R*G.P)/2))
    (min (η/(2*H.b)) (H.r*(1-H.r)/(4*K*H.b)))
  have p : 0 < c := by unfold c;positivity
  have i := min_le_left (1/4:ℝ) (H.δ/(1+2*G.R*G.P)/2)
  have a : c ≤ min (1/4) (H.δ/(1+2*G.R*G.P)/2) := min_le_left _ _
  have j : c ≤ min (η/(2*H.b)) (H.r*(1-H.r)/(4*K*H.b)) := min_le_right _ _
  refine ⟨K,η,c,k,e,p,l,h,a.trans i,?_,?_,?_⟩
  · rw [← lt_div_iff₀ (by positivity)]
    linarith [a.trans (min_le_right _ _)]
  · exact (le_div_iff₀ (by positivity)).mp (j.trans (min_le_left _ _))
  exact (le_div_iff₀ (by positivity)).mp (j.trans (min_le_right _ _))

namespace Buffer
variable (W : Buffer H)

def τ (k : ℕ) := W.c / ((k:ℝ)+1)^3

theorem pos (k : ℕ) : 0 < W.τ k := div_pos W.cp (by positivity)

theorem eq (k : ℕ) : W.τ k*((k:ℝ)+1)^3 = W.c := div_mul_cancel₀ _ (by positivity)

theorem le (k : ℕ) : W.τ k ≤ W.c :=
  div_le_self W.cp.le (one_le_pow₀ (by simp))

theorem lt (k : ℕ) : W.τ k < 1 := by linarith [W.le k,W.small]

theorem ray (k : ℕ) :
    2*W.τ k*((k:ℝ)+1)^2 ≤ 1 ∧ 2*W.τ k*G.R*((k:ℝ)+1)^3*G.P < H.δ-W.τ k ∧ W.τ k < H.δ := by
  have r := G.rp
  have p := G.pp
  have b := W.cp
  have u : ((k:ℝ)+1)^2 ≤ ((k:ℝ)+1)^3 := pow_le_pow_right₀ (by simp) (by decide)
  have e := congrArg (fun t => t*G.R*G.P) (W.eq k)
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left u (W.pos k).le,W.eq k,W.small]
  · linarith [W.le k,W.margin]
  linarith [W.le k,W.margin,show 0 < W.c*G.R*G.P by positivity]

theorem inner (hn : 0 < k) : Nonempty (Chart.Inner H k (W.τ k)) := by
  have p := W.pos k
  have q := sub_pos.mpr (W.lt k)
  have b := H.pb
  have a : H.b ≤ H.b/(1-W.τ k) := (le_div_iff₀ q).mpr (by nlinarith)
  have l : H.b/(1-W.τ k)-H.b ≤ W.τ k*(2*H.b) := by
    rw [sub_le_iff_le_add,div_le_iff₀ q]
    have u := mul_le_mul_of_nonneg_left
      (show W.τ k ≤ 1/2 by linarith [W.le k,W.small]) (mul_pos p b).le
    linarith
  have n : H.b/(1-W.τ k) ≤ H.b+W.η := by
    linarith [mul_le_mul_of_nonneg_right (W.le k) (by positivity : 0 ≤ 2*H.b),W.near]
  apply H.inner hn p (W.lt k) (n.trans W.ext)
  have v : (k:ℝ) ≤ ((k:ℝ)+1)^3 := by
    exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) (by decide))
  have u := (mul_le_mul_of_nonneg_left v p.le).trans_eq (W.eq k)
  have m := W.kp
  have t := (W.lip _ ⟨a,n⟩).trans (mul_le_mul_of_nonneg_left l m.le)
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 4*W.K*H.b),W.drift]

#print axioms inner
end Buffer
end
end Passive.Toeplitz
