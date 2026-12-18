import Passive.Bridge

namespace Passive.Repair
open Core Satellite
noncomputable section
variable {d : ℕ} {a b η l ε r t s : ℝ} {Z : Type} {L : Vec → Z}

/-- A single large noisy gap forces an exact collision with a smaller gap. -/
theorem shrink (hd : 0 < d) (ha : 0 ≤ a) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hi : η ≤ 1/64) (hl : 0 ≤ l) (hu : l ≤ 1)
    (he : 0 ≤ ε) (hom : Homogeneous L)
    {y y' : Vec} (p : Joint d a b η η l ε y t) (q : Joint d a b η η l ε y' s)
    (same : L y = L y') (gap : 128*ε < t-s) :
    ∃ f g, Joint d a b η η l 0 f (s+(t-s)/1024) ∧
      Joint d a b η η l 0 g s ∧ L f = L g := by
  obtain ⟨ht,α,x,hα,hx,hp,hy⟩ := p
  obtain ⟨hs,β,x',hβ,hx',hq,hy'⟩ := q
  have : α = η := le_antisymm hα.2 hα.1
  subst α
  have : β = η := le_antisymm hβ.2 hβ.1
  subst β
  let u := (1+l*η)*t
  let v := (1+l*η)*s
  let δ := (u-v)/1024
  let w := deltaImage η y y'
  let h := solve d v η δ w
  have a₁ := scale_bounds hn hi (ha.trans ht.1) (ht.2.trans hb) hl hu
  have a₂ := scale_bounds hn hi (ha.trans hs.1) (hs.2.trans hb) hl hu
  have hg : 128*ε < u-v := by
    have add := mul_nonneg (mul_nonneg hl hn) (show 0 ≤ t-s by linarith)
    unfold u v
    linarith
  have v0 : 0 ≤ v := a₂.1
  have vm : |v| ≤ 65/256 := by rw [abs_of_nonneg v0]; exact a₂.2
  have hm : |η| ≤ 1/64 := by rw [abs_of_nonneg hn]; exact hi
  have hv : v+δ ≤ 1/3 := by unfold δ u v; linarith [a₁.2,a₂.2]
  have d0 : 0 < δ := by unfold δ; linarith
  have ht' : Band a b (s+(t-s)/1024) := ⟨by linarith [hs.1],by linarith [ht.2]⟩
  have wd : Dark (d+1) w := by
    intro i hi'
    unfold w deltaImage gain
    rw [hy i (by omega),hy' i (by omega)]
    ring
  have we : energy w (d+1) ≤ 512 := by
    have one : ε ≤ 1 := by linarith [ht.2,hs.1]
    apply delta_energy
    · exact gain_energy hx (by rw [abs_of_nonneg a₁.1];linarith [a₁.2]) he one hn hi hp
    · exact gain_energy hx' (by rw [abs_of_nonneg a₂.1];linarith [a₂.2]) he one hn hi hq
  obtain ⟨dark,tail⟩ := solve_spec wd v η δ
  have energyH : energy h d ≤ 4096 := bounded v0 d0.le hv hm tail dark we
  let A := w 0 - step v δ (h 0) - η*h 1
  have head : (u-v)/16 ≤ A :=
    head_positive hx hx' he vm hm hg rfl (near_image hn hi he hp hq) tail dark energyH
  have ap : 0 < A := by linarith
  let k := δ/A
  have k0 : 0 ≤ k := div_nonneg d0.le ap.le
  have kt : k ≤ 1/64 := by
    unfold k
    rw [div_le_iff₀ ap]
    unfold δ
    linarith
  have n : Scene d (liftScene k (fun i => -h i)) :=
    lift_ok hd k0 kt (fun i hi' => by rw [show h i = 0 from dark i hi',neg_zero])
      (by rw [neg_energy]; exact energyH)
  have m : Scene d (liftScene k h) := lift_ok hd k0 kt dark energyH
  let f := crop d (raw η l (s+(t-s)/1024) (liftScene k h))
  let g := crop d (raw η l s (liftScene k (fun j => -h j)))
  refine ⟨f,g,⟨ht',η,_,⟨le_rfl,le_rfl⟩,m,crop_ok d 0 _⟩,
    ⟨hs,η,_,⟨le_rfl,le_rfl⟩,n,crop_ok d 0 _⟩,?_⟩
  exact transfer_eq hom hn (by unfold δ u v; ring) tail
    (show δ = k*A from (div_mul_cancel₀ δ ap.ne').symm)
    (fun i hi' => hy i (by omega)) (fun i hi' => hy' i (by omega)) same

/-- Constants independent of array size and the map. The statement
requires no choice of basis in the readout space. -/
theorem nominal_bound (hd : 0 < d) (ha : 0 ≤ a) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hi : η ≤ 1/64) (hl : 0 ≤ l) (hu : l ≤ 1)
    (he : 0 ≤ ε) (hom : Homogeneous L)
    (ach : Can (Read L (Joint d a b η η l 0)) r) :
    Can (Read L (Joint d a b η η l ε)) (max (64*ε) (1024*r)) := by
  have one (y y' : Vec) (t s : ℝ) (p : Joint d a b η η l ε y t)
      (q : Joint d a b η η l ε y' s) (same : L y = L y') :
      t-s ≤ 2*max (64*ε) (1024*r) := by
    rcases le_or_gt (t-s) (128*ε) with h|h
    · linarith [le_max_left (64*ε) (1024*r)]
    obtain ⟨f,g,hf,hg,eq⟩ := shrink hd ha hb hn hi hl hu he hom p q same h
    have lim := (necessary ach (L g) _ _ ⟨f,hf,eq⟩ ⟨g,hg,rfl⟩).1
    linarith [le_max_right (64*ε) (1024*r)]
  rw [compressed_iff RealWindow.complete_real]
  intro y y' t s p q same
  exact ⟨one y y' t s p q same,one y' y s t q p same.symm⟩

#print axioms shrink
#print axioms nominal_bound
end
end Passive.Repair
