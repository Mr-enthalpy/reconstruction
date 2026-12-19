import Passive.OvalConvex

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set MeasureTheory

def mirror (u : U) : U :=
  ⟨1-u.val,by constructor <;> linarith [u.property.1,u.property.2]⟩

theorem mirror_anti : Antitone mirror := by
  intro u v h
  exact sub_le_sub_left (show u.val ≤ v.val from h) _

theorem mirror_twice (u : U) : mirror (mirror u) = u :=
  Subtype.ext (sub_sub_cancel 1 u.val)

theorem mirror_map : uniform.map mirror = uniform := by
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply mirror_anti.measurable measurableSet_Iic,
    show Iic u = {v : U | v.val ≤ u.val} from rfl,uniform_cdf u.property.2.le,
    uniform,comap_subtype_coe_apply measurableSet_Ioo]
  have e : Subtype.val '' (mirror ⁻¹' {v : U | v.val ≤ u.val}) = Ico (1-u.val) 1 := by
    ext x
    constructor
    · rintro ⟨v,h,rfl⟩
      change 1-v.val ≤ u.val at h
      exact ⟨by linarith,v.property.2⟩
    intro h
    exact ⟨⟨x,by linarith [u.property.2,h.1],h.2⟩,
      show 1-x ≤ u.val by linarith [h.1],rfl⟩
  rw [e,volume_Ico,sub_sub_cancel]

#print axioms mirror_map
end
end Passive.Ellipse.Rim
