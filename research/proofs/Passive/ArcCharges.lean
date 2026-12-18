import Passive.BlockDraw

namespace Passive.Charge
noncomputable section
open MeasureTheory Finset Quantile Real Arc
variable {a b : ℝ} {n j : ℕ}

abbrev Angle := Set.Icc (0:ℝ) (2*π)

instance : Nonempty Angle := ⟨⟨0,le_rfl,by positivity⟩⟩

def arcX (a b : ℝ) : C(Angle, ℂ) :=
  ⟨fun t => Arc.segment a b t,by unfold Arc.segment point; fun_prop⟩
def arcY : C(Angle, ℂ) := ⟨fun t => unitCircle t,by unfold unitCircle; fun_prop⟩

theorem circle_period : Function.Periodic unitCircle (2*π) := by
  intro t
  unfold unitCircle
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    show 2*Complex.I*((t:ℂ)+2*π) = 2*Complex.I*t + 2*π*Complex.I + 2*π*Complex.I by ring]
  rw [Complex.exp_periodic,Complex.exp_periodic]

def wrap (θ : ℝ) : Angle :=
  ⟨toIcoMod (by positivity : 0 < 2*π) 0 θ, by
    have g := toIcoMod_mem_Ico (by positivity : 0 < 2*π) 0 θ
    rw [zero_add] at g
    exact Set.Ico_subset_Icc_self g⟩

theorem wraps (θ : ℝ) :
    arcX a b (wrap θ) = Arc.segment a b θ ∧ arcY (wrap θ) = unitCircle θ := by
  have p : Function.Periodic (Arc.segment a b) (2*π) := by
    intro u
    rw [Arc.segment,point,cos_periodic]
    rfl
  exact ⟨p.sub_zsmul_eq _,circle_period.sub_zsmul_eq _⟩

theorem maximum (a b : ℝ) (n j : ℕ) :
    (∀ t, pairs (sample (arcX a b) arcY (initial n j) t) ≤ peak a b n j) ∧
    ∃ t, pairs (sample (arcX a b) arcY (initial n j) t) = peak a b n j := by
  let S := initial n j
  let f := fun t : Fin n → Angle => pairs (sample (arcX a b) arcY S t)
  let g := fun t : Fin n → ℝ => pairs (fun i => (if i ∈ S then Arc.segment a b else unitCircle) (t i))
  have cont : Continuous f := by
    unfold f pairs sample
    fun_prop
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  have eq (u : Fin n → Angle) : f u = g (fun i => (u i).val) := by
    apply congrArg pairs
    funext i
    by_cases h : i ∈ S <;> simp [sample,chooseBlock,h,arcX,arcY]
  have bound (u : Fin n → ℝ) : g u ≤ f t := by
    have e : g u = f (fun i => wrap (u i)) := by
      apply congrArg pairs
      funext i
      by_cases h : i ∈ S <;> simp [sample,chooseBlock,h,(wraps (a := a) (b := b) (u i)).1,
        (wraps (a := a) (b := b) (u i)).2]
    exact e.le.trans (ht (Set.mem_univ _))
  have sub (u : Fin n → Angle) : f u ≤ peak a b n j :=
    (eq u).le.trans (le_ciSup (f := g) ⟨_,Set.forall_mem_range.mpr bound⟩ _)
  exact ⟨sub,t,le_antisymm (sub t) (ciSup_le bound)⟩

theorem empirical_arc (ab : a < b) (n j m : ℕ) (hn : 2 ≤ n) (hj : j ≤ n) :
    ∃ p, cost (arcX a b) arcY (mass n j) m p ≤ -(log (peak a b n j)/(n:ℝ)^2) + m/(n:ℝ) := by
  obtain ⟨t,ht⟩ := (maximum a b n j).2
  obtain ⟨p,hp⟩ := empirical_cost (arcX a b) arcY (by omega : 0 < n) (initial n j) t
  have eq := hp m
  rw [show (initial n j).card = j by simp [initial,min_eq_left hj]] at eq
  have pos : 0 < peak a b n j := by
    obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
    have h := peak_compare ab hj
    exact h.1.trans_le h.2.1
  refine ⟨p,?_⟩
  rw [eq,← ht,← neg_div]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (score_le (ht.symm ▸ pos) m) (sq_nonneg _)) _

theorem draw_arc (a b : ℝ) (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ n) :
    trialBound (arcX a b) arcY (mass n j) n (-(log (peak a b n j)/(n:ℝ)^2)) := by
  have q := trial (arcX a b) arcY (by omega : 0 < n) (initial n j) (maximum a b n j).1
  rwa [show (initial n j).card = j by simp [initial,min_eq_left hj]] at q

#print axioms empirical_arc
#print axioms draw_arc
end
end Passive.Charge
