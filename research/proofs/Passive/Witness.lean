import Passive.Probes
import Passive.Split

/-! Combining the two-parameter separation with an exact, nonnegative split. -/
namespace Passive.Coherent
noncomputable section
open Split

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Test (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  x : X
  K : X →ₗ[ℝ] Y
  E : X →ₗ[ℝ] Y
  D : X →ₗ[ℝ] Y
  J : Y →ₗ[ℝ] X × ℝ
  n : Y →ₗ[ℝ] ℝ

/-- The leakage term d*R and the error in replacing the normal response
by its limiting value are separately budgeted. -/
structure Test.Valid (v : Test X Y) (d L M R target budget : ℝ) : Prop where
  error : Cap v.E d
  slope : Cap v.D L
  inv : Cap v.J M
  solve : ∀ y, v.K (v.J y).1 + (v.J y).2 • v.D v.x = y
  start : M*(d*‖v.x‖) ≤ R/2
  normal : ∀ x, v.n (v.K x) = 0
  unit : Cap v.n 1
  approx : |target-2*v.n (v.E v.x)| ≤ budget
  margin : ‖v.x‖+R ≤ 2

variable [CompleteSpace X]

theorem witness {s t : ℝ} (hs : 0 ≤ s) (h : s < t) (ht : t ≤ 1/4)
    (l k r : ℝ) (d : ℕ) :
    let F := probe s t l k r kernel (fun i => kernel (if i = 0 then 1 else i-1)) d
    ∃ i j, ∀ (A Q : ℝ) (V : Fin 3 → Test X Y) (P : X → X) (δ L M R : ℝ),
      let g := (t-s)*size A (l*A-k*Q) (r*Q)
      Parts P → 0 ≤ δ → 0 ≤ L → 0 ≤ M → 0 ≤ R →
      M*(δ+2*R*L) ≤ 1/2 → δ*R ≤ g/768 →
      (∀ a, a = i ∨ a = j → (V a).Valid δ L M R (F a A Q) (g/192)) →
      ∃ a, (a = i ∨ a = j) ∧ ∃ (w : X) (u : ℝ),
        let v := V a
        ‖w‖ ≤ R ∧ |u| ≤ R ∧ g ≤ 1536*L* |u| ∧
        (v.K+v.E) (v.x+P (-w)) = (v.K+u • v.D) (v.x+P w) := by
  let F := probe s t l k r kernel (fun i => kernel (if i = 0 then 1 else i-1)) d
  obtain ⟨i,j,sep⟩ := two_probes hs h ht l k r kernel_box (by simp [kernel]) kernel_second d
  refine ⟨i,j,?_⟩
  intro A Q V P δ L M R g hp hd hl hm hr hsmall loss test
  have hsep : g ≤ 48*(|F i A Q| + |F j A Q|) := sep A Q
  have choose : ∃ a, (a=i ∨ a=j) ∧ g ≤ 96* |F a A Q| := by
    rcases le_total |F i A Q| |F j A Q| with e|e
    · exact ⟨j,Or.inr rfl,by linarith⟩
    · exact ⟨i,Or.inl rfl,by linarith⟩
  obtain ⟨a,ha,big⟩ := choose
  let v := V a
  have ok : v.Valid δ L M R (F a A Q) (g/192) := test a ha
  obtain ⟨w,u,hw,hu,eq⟩ := collide hp ok.error ok.slope ok.inv hd hl hm hr hsmall ok.start ok.solve
  refine ⟨a,ha,w,u,hw,hu,?_,eq⟩
  have q := displacement hp ok.error ok.slope hl hd hw v.n ok.unit ok.normal eq
  have m := mul_le_mul_of_nonneg_left ok.margin (mul_nonneg (abs_nonneg u) hl)
  have e := abs_add_le (F a A Q-2*v.n (v.E v.x)) (2*v.n (v.E v.x))
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
  change g ≤ 1536*L* |u|
  linarith [ok.approx]

#print axioms witness
end
end Passive.Coherent
