import Passive.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A rational witness, without solving a quadratic, for the calibration term of (31). -/
namespace Passive.Satellite
open Core

noncomputable section
def raw (η l t : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (frame ((1+l*η)*t) x i + η*x (i+1))/(1+η)

def two (η u : ℝ) : ℕ → ℝ
  | 0 => (1+η)*(5/4+u/2)
  | 1 => (1+η)/2
  | _+2 => 0

theorem two_scene {η u : ℝ} (hη : 0 ≤ η) (hi : η ≤ 1/64)
    (hu : 0 ≤ u) (ht : u ≤ 1/3) {d : ℕ} (hd : 2 ≤ d) : Scene d (two η u) := by
  have left : 1 ≤ two η u 0 := by rw [two]; nlinarith
  have top : two η u 0 ≤ 3/2 := by
    rw [two]
    nlinarith [mul_le_mul hi ht hu (by norm_num : (0:ℝ) ≤ 1/64)]
  have second : 0 ≤ two η u 1 ∧ two η u 1 ≤ 3/4 := by
    rw [two]; constructor <;> linarith
  have zero (i : ℕ) (h : 2 ≤ i) : two η u i = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm, two]
  refine ⟨fun i h => zero i (by omega), ?_,left,?_⟩
  · intro i
    by_cases a : i = 0
    · rw [a]; linarith
    by_cases b : i = 1
    · rw [b]; exact second.1
    rw [zero i (by omega)]
  · have eq (n : ℕ) (hn : 2 ≤ n) : energy (two η u) n = energy (two η u) 2 := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => rw [energy, ih, zero n hn, mul_zero, add_zero]
    rw [eq d hd]
    simp only [energy]
    nlinarith [second.1,second.2]

theorem pixels (η δ l t s : ℝ) (hn : 0 < 1+η) (hn' : 0 < 1+(η+δ))
    (eq : (1+l*(η+δ))*s = (1+l*η)*t-2*δ/5) :
    raw η l t (two η ((1+l*η)*t-2*δ/5)) =
    raw (η+δ) l s (two (η+δ) ((1+l*η)*t)) := by
  funext i
  unfold raw
  rw [eq, div_eq_div_iff hn.ne' hn'.ne']
  cases i with
  | zero => simp only [frame,two]; ring
  | succ i =>
    cases i with
    | zero => simp only [frame,two]; ring
    | succ i =>
      cases i <;> simp only [frame,two] <;> ring

/-- Every member of the pair is legal for the original scene bounds. -/
theorem collision {d : ℕ} {a b η δ l : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1/4) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hi : η+δ ≤ 1/64) (hs : δ ≤ (b-a)/4) (hl : 0 ≤ l) (hu : l ≤ 1) :
    ∃ t s x x', Band a b t ∧ Band a b s ∧ Scene d x ∧ Scene d x' ∧
      raw η l t x = raw (η+δ) l s x' ∧ δ ≤ 3*(t-s) := by
  let t := (a+b)/2
  let u := (1+l*η)*t
  let v := u-2*δ/5
  let c := 1+l*(η+δ)
  let s := v/c
  have ht : a ≤ t ∧ t ≤ b := by unfold t; constructor <;> linarith
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hc : 1 ≤ c := by unfold c; nlinarith
  have hcp : 0 < c := by linarith
  have hc' : c ≤ 65/64 := by
    unfold c
    nlinarith [mul_le_mul_of_nonneg_right hu (add_nonneg hη hδ)]
  have eq : c*s = v := by unfold s; exact mul_div_cancel₀ v hcp.ne'
  have diff : c*(t-s) = δ*(2/5+l*t) := by
    rw [mul_sub,eq]
    unfold v u c
    ring
  have hlt : 0 ≤ l*t := mul_nonneg hl ht0
  have hlt' : l*t ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right hu ht0,ht.2]
  have low : δ ≤ 3*(t-s) := by
    apply (mul_le_mul_iff_right₀ hcp).mp
    nlinarith [mul_le_mul_of_nonneg_right hc' hδ, mul_nonneg hδ hlt]
  have high : t-s ≤ δ := by
    apply (mul_le_mul_iff_right₀ hcp).mp
    nlinarith [mul_le_mul_of_nonneg_left hlt' hδ, mul_le_mul_of_nonneg_right hc hδ]
  have hs' : a ≤ s ∧ s ≤ b := by
    have mid : 2*t = a+b := by unfold t; ring
    constructor <;> linarith [ht.2]
  have v0 : 0 ≤ v := eq ▸ mul_nonneg hcp.le (ha.trans hs'.1)
  have top : u ≤ 1/3 := by
    have bound : 1+l*η ≤ 65/64 := by nlinarith [mul_le_mul_of_nonneg_right hu hη]
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right bound ht0,ht.2]
  have vu : v ≤ u := by unfold v; linarith
  exact ⟨t,s,two η v,two (η+δ) u,ht,hs',
    two_scene hη (by linarith) v0 (vu.trans top) hd,
    two_scene (add_nonneg hη hδ) hi (v0.trans vu) top hd,
    pixels η δ l t s (by linarith) (by linarith) eq,low⟩

/-- One static scene per state. Only the d+1 physical samples are retained. -/
def Joint (d : ℕ) (a b left right l ε : ℝ) (y : ℕ → ℝ) (t : ℝ) :=
  Band a b t ∧ ∃ η x, Band left right η ∧ Scene d x ∧
    Ball d ε y (raw η l t x) ∧ ∀ i > d, y i = 0

def crop (d : ℕ) (y : ℕ → ℝ) (i : ℕ) := if i ≤ d then y i else 0

theorem crop_ok (d : ℕ) (ε : ℝ) (y : ℕ → ℝ) :
    Ball d ε (crop d y) y ∧ ∀ i > d, crop d y i = 0 := by
  have zero (n : ℕ) (hn : n ≤ d+1) : energy (fun i => crop d y i - y i) n = 0 := by
    induction n with
    | zero => rfl
    | succ j ih => rw [energy, ih (by omega), crop, if_pos (by omega), sub_self,mul_zero,add_zero]
  refine ⟨?_,fun i hi => if_neg (by omega)⟩
  unfold Ball
  rw [zero _ le_rfl]
  exact mul_self_nonneg _

theorem hard_pair {Z : Type} (L : (ℕ → ℝ) → Z)
    {d : ℕ} {a b η δ l ε r : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1/4) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hi : η+δ ≤ 1/64) (hl : 0 ≤ l) (hu : l ≤ 1)
    (ach : Can (Read L (Joint d a b η (η+δ) l ε)) r) :
    min δ ((b-a)/4) ≤ 6*r := by
  let q := min δ ((b-a)/4)
  have q0 : 0 ≤ q := le_min hδ (by linarith)
  have q1 : q ≤ δ := min_le_left _ _
  obtain ⟨t,s,x,x',ht,hs,hx,hx',same,gap⟩ :=
    collision hd ha hab hb hη q0 (by linarith) (min_le_right _ _) hl hu
  let y := crop d (raw η l t x)
  have first : Joint d a b η (η+δ) l ε y t :=
    ⟨ht,η,x,⟨le_rfl,by linarith⟩,hx,crop_ok d ε _⟩
  have next : Joint d a b η (η+δ) l ε y s := by
    unfold y
    rw [same]
    exact ⟨hs,η+q,x',⟨by linarith,by linarith⟩,hx',crop_ok d ε _⟩
  have bound := (necessary ach (L y) t s ⟨y,first,rfl⟩ ⟨y,next,rfl⟩).1
  change q ≤ _
  linarith

theorem scale_bounds {η t l : ℝ} (hn : 0 ≤ η) (hi : η ≤ 1/64)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    0 ≤ (1+l*η)*t ∧ (1+l*η)*t ≤ 65/256 := by
  constructor
  · positivity
  · have h := mul_le_mul_of_nonneg_right hl' hn
    nlinarith [mul_le_mul_of_nonneg_right (show 1+l*η ≤ 65/64 by linarith) ht]

def flux (η : ℝ) (x : ℕ → ℝ) (i : ℕ) := x i / (1+η)

theorem flux_bound {η : ℝ} {x : ℕ → ℝ} {d : ℕ} (h : Scene d x) (hn : 0 ≤ η)
    (i : ℕ) : |flux η x i| ≤ 2 := by
  have hh := h.box i
  rw [flux, abs_of_nonneg (div_nonneg hh.1 (by linarith)), div_le_iff₀ (by linarith : 0 < 1+η)]
  linarith [hh.2]

theorem raw_flux (η t l : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    raw η l t x i = frame ((1+l*η)*t) (flux η x) i + η*flux η x (i+1) := by
  cases i <;> simp only [raw, frame, flux, div_eq_mul_inv] <;> ring

theorem noise_coord {d : ℕ} {e : ℝ} {y z : ℕ → ℝ} (he : 0 ≤ e)
    (h : Ball d e y z) (i : ℕ) (hi : i ≤ d) : |y i - z i| ≤ e := by
  obtain ⟨a,b⟩ := coord (x := fun j => y j-z j) (Nat.lt_succ_of_le hi) he h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Simultaneous perturbation of both backward coefficients. -/
theorem recur {d : ℕ} {u v η θ ε : ℝ} {X Y : ℕ → ℝ}
    (he : 0 ≤ ε) (hv : |v| ≤ 65/256) (hθ : |θ| ≤ 1/64)
    (box : ∀ i, |X i| ≤ 2) (dark : ∀ i ≥ d, X i = 0 ∧ Y i = 0)
    (anchor : 63/64 ≤ X 0)
    (close : ∀ i ≤ d, |frame u X i + η*X (i+1) - (frame v Y i + θ*Y (i+1))| ≤ 2*ε) :
    |u-v| ≤ 12*(ε+|η-θ|) := by
  let G := ε+|η-θ|+|u-v|
  have g0 : 0 ≤ G := by unfold G; positivity
  have err (i j : ℕ) (bi : |X i-Y i| ≤ 11/4*G) (bj : |X j-Y j| ≤ 11/4*G) :
      |u*X i-v*Y i| + |η*X j-θ*Y j| ≤ 2*|u-v|+2*|η-θ|+759/1024*G := by
    rw [show u*X i-v*Y i = (u-v)*X i+v*(X i-Y i) by ring,
      show η*X j-θ*Y j = (η-θ)*X j+θ*(X j-Y j) by ring]
    apply le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    simp only [abs_mul]
    linarith [mul_le_mul hv bi (abs_nonneg _) (by norm_num),
      mul_le_mul hθ bj (abs_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_left (box i) (abs_nonneg (u-v)),
      mul_le_mul_of_nonneg_left (box j) (abs_nonneg (η-θ))]
  have back (i : ℕ) : |X i-Y i| ≤ 11/4*G := by
    by_cases hi : i ≥ d
    · rw [(dark i hi).1,(dark i hi).2,sub_zero,abs_zero]; positivity
    have step (n j : ℕ) (h : j+n=d) :
        |X j-Y j| ≤ 11/4*G ∧ |X (j+1)-Y (j+1)| ≤ 11/4*G := by
      induction n generalizing j with
      | zero =>
        have a := dark j (by omega)
        have b := dark (j+1) (by omega)
        rw [a.1,a.2,b.1,b.2,sub_zero,abs_zero]
        constructor <;> positivity
      | succ n ih =>
        obtain ⟨a,b⟩ := ih (j+1) (by omega)
        refine ⟨?_,a⟩
        have H := close (j+1) (by omega)
        simp only [frame] at H
        have E := err _ _ a b
        have c := abs_le.mp H
        have w := abs_le.mp (le_refl |u*X (j+1)-v*Y (j+1)|)
        have w' := abs_le.mp (le_refl |η*X (j+1+1)-θ*Y (j+1+1)|)
        have gEq : G = ε+|η-θ|+|u-v| := rfl
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (step (d-i) i (by omega)).1
  have h := close 0 (Nat.zero_le _)
  simp only [frame] at h
  have h₁ : |(u-v)*X 0| ≤ 2*ε + |v| * |X 0-Y 0| + |η-θ| * |X 1| + |θ| * |X 1-Y 1| := by
    rw [show (u-v)*X 0 = (u*X 0+η*X 1-(v*Y 0+θ*Y 1))-v*(X 0-Y 0)-
      (η-θ)*X 1-θ*(X 1-Y 1) by ring]
    apply le_trans (abs_sub _ _)
    apply add_le_add _ (by rw [abs_mul])
    apply le_trans (abs_sub _ _)
    apply add_le_add _ (by rw [abs_mul])
    apply le_trans (abs_sub _ _)
    exact add_le_add h (by rw [abs_mul])
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ X 0)] at h₁
  have gEq : G = ε+|η-θ|+|u-v| := rfl
  linarith [mul_le_mul hv (back 0) (abs_nonneg _) (by norm_num),
    mul_le_mul hθ (back 1) (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (box 1) (abs_nonneg (η-θ)),
    mul_le_mul_of_nonneg_left anchor (abs_nonneg (u-v)), abs_nonneg (η-θ)]

theorem full_upper {d : ℕ} {a b left right l ε : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1/4) (hleft : 0 ≤ left) (hr : right ≤ 1/64)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε) :
    Can (Joint d a b left right l ε) (7*(ε+(right-left))) := by
  apply sufficient RealWindow.complete_real
  rintro y t s ⟨ht,η,x,hη,hx,p,_⟩ ⟨hs,θ,x',hθ,hx',q,_⟩
  have hn := hleft.trans hη.1
  have hn' := hleft.trans hθ.1
  have hi := hη.2.trans hr
  have hi' := hθ.2.trans hr
  have st := scale_bounds hn' hi' (ha.trans hs.1) (hs.2.trans hb) hl hu
  have aux : |(1+l*η)*t-(1+l*θ)*s| ≤ 12*(ε+|η-θ|) := by
    apply recur (d := d) (Y := flux θ x') he (by rw [abs_of_nonneg st.1];exact st.2)
      (by rw [abs_of_nonneg hn'];exact hi') (flux_bound hx hn)
    · intro i hd; simp only [flux,hx.dark i hd,hx'.dark i hd,zero_div,and_self]
    · rw [flux,le_div_iff₀ (by linarith : 0 < 1+η)]
      linarith [hx.anchor]
    · intro i hii
      rw [← raw_flux,← raw_flux]
      obtain ⟨l₁,u₁⟩ := abs_le.mp (noise_coord he p i hii)
      obtain ⟨l₂,u₂⟩ := abs_le.mp (noise_coord he q i hii)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have width : |η-θ| ≤ right-left := abs_le.mpr
    ⟨by linarith [hη.1,hθ.2],by linarith [hη.2,hθ.1]⟩
  have bound : |l*s| ≤ 1 := by
    have hsn := ha.trans hs.1
    rw [abs_of_nonneg (mul_nonneg hl hsn)]
    linarith [mul_le_mul_of_nonneg_right hu hsn,hs.2]
  have big : 1 ≤ 1+l*η := by linarith [mul_nonneg hl hn]
  have eq : (1+l*η)*(t-s) = (1+l*η)*t-(1+l*θ)*s - l*s*(η-θ) := by ring
  have k := abs_sub ((1+l*η)*t-(1+l*θ)*s) (l*s*(η-θ))
  rw [← eq,abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+l*η),abs_mul] at k
  have := abs_le.mp (show |t-s| ≤ 2*(7*(ε+(right-left))) by
    linarith [mul_le_mul_of_nonneg_right bound (abs_nonneg (η-θ)),
      mul_le_mul_of_nonneg_right big (abs_nonneg (t-s)),abs_nonneg (η-θ)])
  exact ⟨this.2,by linarith [this.1]⟩

theorem noise_pair {Z : Type} (L : (ℕ → ℝ) → Z)
    {d : ℕ} {a b η δ l ε r : ℝ} (hd : 0 < d)
    (hab : a ≤ b) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε)
    (ach : Can (Read L (Joint d a b η (η+δ) l ε)) r) :
    min ε (b-a) ≤ 2*r := by
  let q := min ε (b-a)
  have q0 : 0 ≤ q := le_min he (by linarith)
  have q1 : q ≤ ε := min_le_left _ _
  have q2 : q ≤ b-a := min_le_right _ _
  let y := crop d (raw η l a (spot ℝ))
  have first : Joint d a b η (η+δ) l ε y a :=
    ⟨⟨le_rfl,hab⟩,η,spot ℝ,⟨le_rfl,by linarith⟩,admissible hd,crop_ok d ε _⟩
  let v := (1+l*η)*q/(1+η)
  have vlo : 0 ≤ v := by unfold v; positivity
  have vhi : v ≤ ε := by
    unfold v
    apply le_trans _ q1
    rw [div_le_iff₀ (by linarith : 0 < 1+η),mul_comm q]
    exact mul_le_mul_of_nonneg_right (by nlinarith) q0
  have diff : (fun i => y i - raw η l (a+q) (spot ℝ) i) =
      fun i => if i = 0 then -v else 0 := by
    funext i
    cases i with
    | zero =>
      simp only [y,crop,if_pos (Nat.zero_le d),raw,frame,spot,if_true,Nat.succ_ne_zero,
        if_false,v,div_eq_mul_inv]
      ring
    | succ j =>
      by_cases hj : j+1 ≤ d
      · simp only [y,crop,if_pos hj,raw,frame,spot,Nat.succ_ne_zero,if_false]
        ring
      · have hj' : j ≠ 0 := by omega
        simp only [y,crop,if_neg hj,raw,frame,spot,Nat.succ_ne_zero,if_false,hj']
        ring
  have next : Joint d a b η (η+δ) l ε y (a+q) := by
    refine ⟨⟨by linarith,by linarith⟩,η,spot ℝ,⟨le_rfl,by linarith⟩,admissible hd,
      ?_,(crop_ok d ε (raw η l a (spot ℝ))).2⟩
    unfold Ball
    rw [diff,spot_energy]
    nlinarith
  have bound := (necessary ach (L y) (a+q) a ⟨y,next,rfl⟩ ⟨y,first,rfl⟩).1
  change q ≤ _
  linarith

theorem combined_lower {Z : Type} (L : (ℕ → ℝ) → Z)
    {d : ℕ} {a b η δ l ε r : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1/4) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hi : η+δ ≤ 1/64) (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε)
    (ach : Can (Read L (Joint d a b η (η+δ) l ε)) r) :
    min (ε+δ) (b-a) ≤ 26*r := by
  have cal := hard_pair L hd ha hab hb hη hδ hi hl hu ach
  have noise := noise_pair L (by omega) hab.le hη hδ hl hu he ach
  have h : 0 ≤ r := by linarith [le_min he (sub_nonneg.mpr hab.le)]
  rcases le_total δ ((b-a)/4) with low|high
  · rw [min_eq_left low] at cal
    rcases le_total ε (b-a) with lo|hi'
    · rw [min_eq_left lo] at noise
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hi'] at noise
      exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right high] at cal
    exact (min_le_right _ _).trans (by linarith)

#print axioms noise_pair
#print axioms combined_lower
#print axioms full_upper

#print axioms recur
#print axioms hard_pair
#print axioms pixels
#print axioms collision
end
end Passive.Satellite
