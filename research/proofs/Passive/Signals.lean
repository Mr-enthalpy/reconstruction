import Passive.Repair

namespace Passive.Repair
open Core Satellite
noncomputable section

def out (u η : ℝ) (x : Vec) (i : ℕ) := right x i + u*x i + η*x (i+1)
def gain (η : ℝ) (y : Vec) (i : ℕ) := (1+η)*y i

theorem out_raw (l t η : ℝ) (hη : 0 ≤ η) (x : Vec) (i : ℕ) :
    out ((1+l*η)*t) η x i = (1+η)*raw η l t x i := by
  unfold raw
  rw [mul_div_cancel₀ _ (show 1+η ≠ 0 by linarith)]
  cases i <;> simp [out,frame,right]

theorem four (a b c e : ℝ) : (a+b+c+e)*(a+b+c+e) ≤ 4*(a*a+b*b+c*c+e*e) := by
  linarith [sq_nonneg (a-b),sq_nonneg (c-e),sq_nonneg (a+b-(c+e))]

variable {d : ℕ} {x x' y y' : Vec} {l t s η ε : ℝ}

theorem gain_energy (hx : Scene d x) (hu : |(1+l*η)*t| ≤ 1) (he : 0 ≤ ε)
    (he' : ε ≤ 1) (hn : 0 ≤ η) (hi : η ≤ 1/64) (hy : Ball d ε y (raw η l t x)) :
    energy (gain η y) (d+1) ≤ 64 := by
  let e := fun i => y i - raw η l t x i
  have aux (n : ℕ) : energy (gain η y) n ≤ 4*(energy (right x) n +
      energy x n + energy (fun i => x (i+1)) n + 4*energy e n) := by
    induction n with
    | zero => simp [energy]
    | succ n ih =>
      have b := four (right x n) ((1+l*η)*t*x n) (η*x (n+1)) ((1+η)*e n)
      have eq : right x n + (1+l*η)*t*x n + η*x (n+1) + (1+η)*e n = gain η y n := by
        have h := out_raw l t η hn x n
        unfold out at h
        unfold gain e
        linarith
      rw [eq] at b
      have m : |η| ≤ 1 := by rw [abs_of_nonneg hn]; linarith
      have k : |1+η| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      simp only [energy]
      linarith [scalar_sq (x := x n) hu,scalar_sq (x := x (n+1)) m,scalar_sq (x := e n) k]
  have a := shift_energy x (d+1)
  have dx : Dark d x := hx.dark
  have dx' : Dark (d+1) x := fun j hj => dx _ (by omega)
  rw [pad dx',pad dx] at a
  have en : energy e (d+1) ≤ ε*ε := hy
  have c : ε*ε ≤ 1 := by nlinarith
  have h := aux (d+1)
  rw [(total x d).1,pad dx] at h
  linarith [hx.bound]

def deltaImage (η : ℝ) (y y' : Vec) (i : ℕ) := gain η y i - gain η y' i

theorem delta_energy (hy : energy (gain η y) (d+1) ≤ 64)
    (hy' : energy (gain η y') (d+1) ≤ 64) :
    energy (deltaImage η y y') (d+1) ≤ 512 := by
  have b := energy_transfer (gain η y') (gain η y) (deltaImage η y y') (-1) (d+1)
    (fun i => by unfold deltaImage; ring)
  linarith

def Near (d : ℕ) (w x x' : Vec) (u v η ε : ℝ) :=
  ∀ i ≤ d, |w i - (out u η x i - out v η x' i)| ≤ 4*ε

theorem near_image (hn : 0 ≤ η) (hi : η ≤ 1/64) (he : 0 ≤ ε)
    (p : Ball d ε y (raw η l t x)) (q : Ball d ε y' (raw η l s x')) :
    Near d (deltaImage η y y') x x' ((1+l*η)*t) ((1+l*η)*s) η ε := by
  intro i hi'
  rw [out_raw _ _ _ hn,out_raw _ _ _ hn]
  unfold deltaImage gain
  obtain ⟨a,b⟩ := abs_le.mp (noise_coord he p i hi')
  obtain ⟨c,e⟩ := abs_le.mp (noise_coord he q i hi')
  have hn' : 0 ≤ 1+η := by linarith
  have m := mul_le_mul_of_nonneg_left (show 1+η ≤ 2 by linarith) he
  have a' := mul_le_mul_of_nonneg_left a hn'
  have b' := mul_le_mul_of_nonneg_left b hn'
  have c' := mul_le_mul_of_nonneg_left c hn'
  have e' := mul_le_mul_of_nonneg_left e hn'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {u v δ : ℝ} {w h : Vec}

theorem head_positive (hx : Scene d x) (hx' : Scene d x')
    (he : 0 ≤ ε) (hv : |v| ≤ 65/256) (hη : |η| ≤ 1/64)
    (gap : 128*ε < u-v) (shift : δ = (u-v)/1024)
    (near : Near d w x x' u v η ε) (ht : Tail v η δ w h) (dark : Dark d h)
    (bound : energy h d ≤ 4096) :
    (u-v)/16 ≤ w 0 - step v δ (h 0) - η*h 1 := by
  let g := u-v
  have g0 : 0 < g := by unfold g; linarith
  have hh (i : ℕ) : |h i| ≤ 64 := by
    by_cases a : i < d
    · have b := coord a (by norm_num : (0:ℝ) ≤ 64)
        (show energy h d ≤ 64*64 by linarith)
      exact abs_le.mpr ⟨by linarith [b.2],by linarith [b.1]⟩
    · rw [dark i (by omega),abs_zero]; norm_num
  let D := fun i => h i - (x i - x' i)
  have aux (i : ℕ) (a : |D i| ≤ 3*g) (b : |D (i+1)| ≤ 3*g) :
      |v*D i| + |η*D (i+1)| + δ*plus (h i) ≤ (88/100)*g := by
    rw [abs_mul,abs_mul]
    have c := mul_le_mul hv a (abs_nonneg _) (by norm_num)
    have e := mul_le_mul hη b (abs_nonneg _) (by norm_num)
    have p := mul_le_mul_of_nonneg_left ((parts (h i)).2.1.trans (hh i))
        (show 0 ≤ δ by linarith)
    have ge : g = u-v := rfl
    linarith
  have back (n i : ℕ) (k : i+n=d) : |D i| ≤ 3*g ∧ |D (i+1)| ≤ 3*g := by
    induction n generalizing i with
    | zero =>
      have z (j : ℕ) (hj : j ≥ d) : D j = 0 := by
        unfold D; rw [dark j hj,hx.dark j hj,hx'.dark j hj]; ring
      rw [z i (by omega),z (i+1) (by omega),abs_zero]
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨a,b⟩ := ih (i+1) (by omega)
      refine ⟨?_,a⟩
      have c := aux (i+1) a b
      have z := ht i
      unfold step at z
      have p := near (i+1) (by omega)
      simp only [out,right] at p
      have aa := abs_le.mp (le_refl |v*D (i+1)|)
      have bb := abs_le.mp (le_refl |η*D (i+1+1)|)
      have cc := mul_le_mul_of_nonneg_left (hx.box (i+1)).2 g0.le
      have dd := mul_nonneg g0.le (hx.nonneg (i+1))
      have pp := mul_nonneg (show 0 ≤ δ by linarith) (parts (h (i+1))).1
      obtain ⟨p1,p2⟩ := abs_le.mp p
      obtain ⟨a1,a2⟩ := aa
      obtain ⟨b1,b2⟩ := bb
      unfold D at a1 a2 b1 b2 c ⊢
      unfold g at cc dd c ⊢
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨a,b⟩ := back d 0 (by omega)
  have c := aux 0 a b
  have p := (abs_le.mp (near 0 (Nat.zero_le _))).1
  simp only [out,right] at p
  have aa := le_abs_self (v*D 0)
  have bb := le_abs_self (η*D 1)
  have cc := mul_le_mul_of_nonneg_left hx.anchor g0.le
  unfold step
  unfold D at aa bb c
  unfold g at cc c
  linarith

#print axioms gain_energy
#print axioms head_positive
end
end Passive.Repair
