import Passive.NodeSpacing

namespace Passive.Nodes
noncomputable section
open MeasureTheory Set
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {x : Fin n → ℝ}

def Midpoints (μ : Measure ℝ) (x : Fin n → ℝ) :=
  ∀ i, n * μ.real (Iio (x i)) ≤ (i.val:ℝ)+1/2 ∧
       (i.val:ℝ)+1/2 ≤ n * μ.real (Iic (x i))

def hits (s : Set ℝ) (x : Fin n → ℝ) := fun i => s.indicator (fun _ => (1:ℝ)) (x i)

theorem Midpoints.prefix (h : Midpoints μ x) {s : Set ℝ} (hs : IsLowerSet s) :
    Prefix n (n*μ.real s) (hits s x) := by
  intro i
  by_cases p : x i ∈ s
  · exact Or.inr ⟨indicator_of_mem p _,(h i).2.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (show Iic (x i) ⊆ s from fun _ ht => hs ht p)) (Nat.cast_nonneg _))⟩
  · have sub : s ⊆ Iio (x i) := fun _ hy => lt_of_not_ge fun e => p (hs e hy)
    exact Or.inl ⟨indicator_of_notMem p _,(mul_le_mul_of_nonneg_left
      (measureReal_mono sub) (Nat.cast_nonneg _)).trans (h i).1⟩

theorem split_interval {s : Set ℝ} (hs : OrdConnected s) :
    ∃ a b : Set ℝ, IsLowerSet a ∧ IsLowerSet b ∧ a ⊆ b ∧ s = b \ a := by
  let b := {x : ℝ | ∃ y ∈ s, x ≤ y}
  have low : IsLowerSet b := by
    rintro x y h ⟨w,hw,e⟩
    exact ⟨w,hw,h.trans e⟩
  refine ⟨b \ s,b,?_,low,diff_subset,?_⟩
  · rintro x y h ⟨hx,hy⟩
    refine ⟨low h hx,fun q => hy ?_⟩
    obtain ⟨w,hw,e⟩ := hx
    exact hs.out q hw ⟨h,e⟩
  · have : s ⊆ b := fun x hx => ⟨x,hx,le_rfl⟩
    exact (diff_diff_cancel_left this).symm

theorem Midpoints.cut (h : Midpoints μ x) {s : Set ℝ}
    (hs : OrdConnected s ∨ OrdConnected sᶜ) :
    ArcSample n (hits s x) (μ.real s) := by
  have up (t : Set ℝ) : (n:ℝ)*μ.real t ≤ n :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) measureReal_le_one
  have diff (a b : Set ℝ) (ab : a ⊆ b) (i : Fin n) :
      hits (b \ a) x i = hits b x i - hits a x i := by
    by_cases u : x i ∈ a
    · simp [hits,indicator,u,ab u]
    · by_cases w : x i ∈ b
      · have e : x i ∈ b \ a := ⟨w,u⟩
        simp [hits,indicator,w,u,e]
      · have e : x i ∉ b \ a := fun h => w h.1
        simp [hits,indicator,w,u,e]
  refine ⟨measureReal_nonneg,measureReal_le_one,?_⟩
  rcases hs with hs|hs
  · obtain ⟨a,b,ha,hb,ab,rfl⟩ := split_interval hs
    refine ⟨_,_,_,_,by positivity,up a,by positivity,up b,h.prefix ha,h.prefix hb,
      Or.inl ⟨?_,diff a b ab⟩⟩
    rw [measureReal_diff ab ha.ordConnected.measurableSet,mul_sub]
  · obtain ⟨a,b,ha,hb,ab,e⟩ := split_interval hs
    refine ⟨_,_,_,_,by positivity,up a,by positivity,up b,h.prefix ha,h.prefix hb,
      Or.inr ⟨?_,?_⟩⟩
    · have g := measureReal_compl (μ := μ) hs.measurableSet
      rw [compl_compl,show μ.real univ = 1 by simp [measureReal_def],e,
        measureReal_diff ab ha.ordConnected.measurableSet] at g
      rw [g]; ring
    · intro i
      rw [← diff a b ab,← e]
      by_cases u : x i ∈ s <;> simp [hits,indicator,u]

#print axioms Midpoints.cut
end
end Passive.Nodes
