import Passive.RayPencil

namespace Passive.Ray.Pencil
noncomputable section
open Filter Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {P : Pencil X Y} {z w : ℂ} {C : ℝ} {U : Set ℂ}

def Left (P : Pencil X Y) (z : ℂ) (f : Y →ₗ[ℂ] ℂ) :=
  f P.e = 1 ∧ ∀ x, f (P.F x) = z*f (P.G x)

def augmented (P : Pencil X Y) (z : ℂ) : (ℂ × X) →ₗ[ℂ] Y where
  toFun t := t.1 • P.e + (P.F t.2 - z • P.G t.2)
  map_add' := by intro a b;simp [add_smul,smul_add];abel
  map_smul' := by
    intro a b
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,smul_add,RingHom.id_apply,
      smul_eq_mul,mul_smul]
    rw [smul_comm z a]

theorem left_exists [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (dim : Module.finrank ℂ Y = 1 + Module.finrank ℂ X) (h : P.inner C z) :
    ∃ f, P.Left z f := by
  have sur : Function.Surjective (P.augmented z) := by
    intro y
    obtain ⟨b,x,e,_⟩ := h y
    exact ⟨(b,x),e.symm⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := P.augmented z) (by rw [Module.finrank_prod,dim,Module.finrank_self])).mpr sur
  let A := LinearEquiv.ofBijective (P.augmented z) ⟨inj,sur⟩
  let f := (LinearMap.fst ℂ ℂ X).comp A.symm.toLinearMap
  have e (b : ℂ) (x : X) : f (b • P.e+(P.F x-z • P.G x)) = b := by
    change (A.symm (A (b,x))).1 = b
    rw [A.symm_apply_apply]
  refine ⟨f,by simpa using e 1 0,fun x => ?_⟩
  have a := e 0 x
  rw [zero_smul,zero_add,map_sub,map_smul,smul_eq_mul] at a
  exact sub_eq_zero.mp a

theorem Left.action {f : Y →ₗ[ℂ] ℂ} (h : P.Left w f) {y : Y} {b : ℂ} {x : X}
    (e : y = b • P.e + (P.F x-z • P.G x)) :
    f y = b+(w-z)*f (P.G x) := by
  rw [e,map_add,map_smul,map_sub,map_smul,h.1,h.2,smul_eq_mul,smul_eq_mul]
  ring

theorem Left.estimate {f : Y →ₗ[ℂ] ℂ} (h : P.Left z f) (i : P.inner C z) (y : Y) :
    ‖f y‖ ≤ C*‖y‖ := by
  obtain ⟨b,x,e,m,_⟩ := i y
  rw [h.action e,sub_self,zero_mul,add_zero]
  exact m

theorem Left.unique {f g : Y →ₗ[ℂ] ℂ} (h : P.Left z f) (l : P.Left z g) (i : P.inner C z) :
    f = g := by
  ext1 y
  obtain ⟨b,x,e,_⟩ := i y
  rw [h.action e,l.action e,sub_self,zero_mul,zero_mul]

theorem holomorphic {v : ℂ → Y →ₗ[ℂ] ℂ} (left : ∀ z ∈ U, P.Left z (v z))
    (solve : ∀ z ∈ U, P.inner C z) (y : Y) :
    DifferentiableOn ℂ (fun z => v z y) U := by
  intro z hz
  obtain ⟨b,x,e,_⟩ := solve z hz y
  obtain ⟨d,t,g,_⟩ := solve z hz (P.G x)
  suffices HasDerivWithinAt (fun j => v j y) (v z (P.G x)) U z from this.differentiableWithinAt
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun w => ‖w-z‖*(C*‖P.G t‖)) (𝓝[U \ {z}] z) (𝓝 0) := by
    have f : Tendsto (fun w : ℂ => w) (𝓝[U \ {z}] z) (𝓝 z) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((f.sub (tendsto_const_nhds (x := z))).norm.mul
      (tendsto_const_nhds (x := C*‖P.G t‖)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with w hw
  have a := left w hw.1
  have m := left z hz
  have n : w ≠ z := hw.2
  have s : slope (fun j => v j y) z w = v w (P.G x) := by
    rw [slope_def_field]
    rw [a.action e,m.action e,sub_self,zero_mul,add_zero,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr n)]
  rw [s,a.action g,m.action g,sub_self,zero_mul,add_zero,add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left (a.estimate (solve w hw.1) _) (norm_nonneg _)

#print axioms left_exists
#print axioms holomorphic
end
end Passive.Ray.Pencil
