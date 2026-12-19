import Passive.OvalDimension

namespace Passive.Ellipse.Example
noncomputable section
open Family Set

def specimen : Family := ⟨1/8,129/1024,1,by norm_num,by norm_num,by norm_num,by norm_num,le_rfl⟩

def ends (b : Bool) : ℝ := if b then 1/64 else 0
def contact : Option Bool → ℝ
  | none => 1/128
  | some b => ends b

theorem contrast :
    spread ends (1/64) ∧ spread contact (1/64) ∧
    specimen.exactFrame ends 1 ∧ ¬specimen.exactFrame contact 1 ∧
    (∀ d, ¬specimen.exactFrame ends (d+2)) ∧
    (∀ d k ε, 0 ≤ ε → specimen.jointRisk ends d k ε = 1/2048) := by
  have a (i : Bool) : ends i ∈ Icc (0:ℝ) (1/64) := by cases i <;> norm_num [ends]
  have b (i : Option Bool) : contact i ∈ Icc (0:ℝ) (1/64) := by
    cases i with
    | none => norm_num [contact]
    | some i => exact a i
  have g : spread ends (1/64) := by
    refine ⟨?_,fun r h => ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [ends]
    · simpa [ends,abs_of_pos (by norm_num : (0:ℝ) < 1/64)] using h true false
  have t : spread contact (1/64) := by
    refine ⟨?_,fun r h => ?_⟩
    · intro i j
      dsimp only
      rw [abs_le]
      constructor <;> linarith [(b i).1,(b i).2,(b j).1,(b j).2]
    · have r1 := h (some true) (some false)
      norm_num [contact,ends] at r1
      exact r1
  refine ⟨g,t,(specimen.two_iff a).mpr ?_,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> norm_num [specimen,ends,flux]
  · intro h
    have q := (specimen.two_iff b).mp h (some false) none (by norm_num [contact,ends])
    norm_num [specimen,ends,contact,flux] at q
  · intro d h
    have q := (specimen.many_iff a d).mp h true false
    norm_num [ends] at q
  · intro d k ε p
    rw [specimen.saturated a g p (by norm_num [specimen])]
    norm_num [specimen]

#print axioms contrast
end
end Passive.Ellipse.Example
