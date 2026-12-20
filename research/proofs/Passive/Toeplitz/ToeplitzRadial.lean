import Passive.Toeplitz.ToeplitzBuffer
import Passive.Toeplitz.ToeplitzScale

namespace Passive.Toeplitz.Pair
noncomputable section
open Real Ray Set Leak Period
open scoped ComplexConjugate

variable {S : Pair} {H : Chart S.G} (W : Buffer H)
  {d k : ℕ} {v : H.I → Leak.V (d+1)}

/-- The radial gauge and a chart supply every geometric hypothesis of the
finite matrix-pencil theorem. The remaining Left certificates are explicit. -/
theorem radial_outer_certificate :
    let b := S.budget (W.pos k)
    ∀ x ∈ frontier (S.G.region (W.τ k)),
      ∃ h : ℂ, h ≠ 0 ∧
        (∀ i, ‖h‖*((k:ℝ)+1)^3 < ‖x-H.z i‖) ∧
        ∀ j ∈ Finset.Icc 1 (k+1),
          sample x h j ∉ S.G.region (W.τ k) ∧
            b.fits (mix S.f S.g (sample x h j)) := by
  let τ := W.τ k
  have tp : 0 < τ := W.pos k
  have tq : τ < 1 := W.lt k
  dsimp
  intro x hx
  obtain ⟨h,hnz,hdist,hfit⟩ :=
    S.G.extrapolate tp tq (W.ray k).1 (W.ray k).2.1 hx
  refine ⟨h,hnz,fun i => hdist (H.z i) (H.margin i),?_⟩
  intro j hj
  have e := hfit j hj
  refine ⟨?_, Pair.outside S tp e.1 e.2⟩
  intro hz
  exact (show S.G.ρ (sample x h j) < 1-τ from hz).not_ge (by linarith [e.1])

end

noncomputable section
open Real Ray Set Leak Period
open scoped ComplexConjugate
variable {S : Pair} {H : Chart S.G} (W : Buffer H)
  {d k : ℕ} {v : H.I → Leak.V (d+1)}

theorem finite_window
    (hn : 0 < k) (fd : Regular S.f) (gd : Regular S.g)
    (mg : ∀ w, ‖w‖ = 1 → ‖S.g w‖ ≤ S.M)
    (nv : ∀ i, (pencil fd gd d).Left (H.z i) (row _ (v i)))
    (length : (S.budget (W.pos k)).length k ≤ d) :
    let b := S.budget (W.pos k)
    let V := closedValue (Ellipse.rapidity H.r)
    exp (-(k:ℝ)*V) ≤
        (2*S.G.R)*(1+4*((k:ℝ)+1)*exp 1*b.C)*((k:ℝ)+1)*b.C*
          width k v ∧
    width k v ≤ b.C*exp 2*((k:ℝ)+1)^2*
      exp (-(k:ℝ)*V) := by
  let τ := W.τ k
  have tp : 0 < τ := W.pos k
  obtain ⟨I⟩ := W.inner hn
  dsimp
  change (let V := closedValue (Ellipse.rapidity H.r);
    exp (-(k:ℝ)*V) ≤
        (2*S.G.R)*(1+4*((k:ℝ)+1)*exp 1*(S.budget tp).C)*((k:ℝ)+1)*(S.budget tp).C*
          width k v ∧
    width k v ≤ (S.budget tp).C*exp 2*((k:ℝ)+1)^2*
      exp (-(k:ℝ)*V))
  apply (S.budget tp).window (p := fd) (q := gd) (mg := mg) (hn := hn)
    (l := length) (rp := H.rp) (rq := H.rq) (R := 2*S.G.R)
    (U := S.G.region τ) (W := S.G.region 0) (I := H.I) (z := H.z) (v := v)
    (t := I.t) (φ := I.φ) (u := I.u) (ψ := H.ψ)
  · exact S.G.opened τ
  · exact S.G.bounded (le_of_lt tp)
  · intro i
    change S.G.ρ (H.z i) < 1-τ
    linarith [H.margin i, (W.ray k).2.2]
  · intro z hz
    exact Pair.inside S tp (S.G.closed hz)
  · intro x hx
    obtain ⟨h,hnz,hdist,hfit⟩ :=
      S.G.extrapolate tp (W.lt k) (W.ray k).1 (W.ray k).2.1 hx
    refine ⟨h,hnz,fun i => hdist (H.z i) (H.margin i),?_⟩
    intro j hj
    have e := hfit j hj
    refine ⟨?_, Pair.outside S tp e.1 e.2⟩
    intro hz
    exact (show S.G.ρ (sample x h j) < 1-τ from hz).not_ge (by linarith [e.1])
  · exact nv
  · exact S.G.opened 0
  · exact S.G.nested tp
  · exact H.hd
  · intro x hx
    have hm := H.maps hx
    simpa [disk, Metric.mem_ball, dist_zero_right] using hm
  · exact H.surj
  · nlinarith [S.G.rp]
  ·
    intro i x hx
    apply (norm_sub_le _ _).trans
    have bx : ‖x‖ ≤ S.G.R := by
      exact (S.G.bound x).trans (mul_le_of_le_one_right S.G.rp.le
        (by simpa using S.G.closed (subset_closure hx)))
    have bi : ‖H.z i‖ ≤ S.G.R := by
      exact (S.G.bound (H.z i)).trans (mul_le_of_le_one_right S.G.rp.le
        (by simpa [Chart.z] using S.G.closed (subset_closure
          (H.seg i.val ⟨i.property.1, i.property.2.trans H.bc.le⟩))))
    linarith
  · exact I.tp
  · exact I.tq
  · exact I.lim
  · exact I.di
  · exact I.maps
  · exact I.seg
  · exact I.onto
  · exact I.axis

end
end Passive.Toeplitz.Pair
