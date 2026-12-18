import Passive.Euclid

namespace Passive.Sensor
noncomputable section
open Core Split Kernel Leak
variable {Θ : Type} {d n k : ℕ} {a b τ L ε r : ℝ}
abbrev Camera (d n : ℕ) := Pencil (Space d) (Space n)
abbrev Ratios (a b : ℝ) := Set.Icc a b

def Obs (o : Fin d) (C : Θ → Camera d n) (a b ε : ℝ) (y : Space n) (t : ℝ) :=
  t ∈ Set.Icc a b ∧ ∃ θ x, Valid o x ∧ ‖y - (C θ).op t x‖ ≤ ε

def radii (o : Fin d) (C : Θ → Camera d n) (a b ε : ℝ) (k : ℕ) :=
  {r : ℝ | 0 ≤ r ∧ ∃ A : V k →ₗ[ℝ] Space n, Can (Read (read A) (Obs o C a b ε)) r}

def risk (o : Fin d) (C : Θ → Camera d n) (a b ε : ℝ) (k : ℕ) :=
  sInf (radii o C a b ε k)

def curve (N : Ratios a b → Space n) (t : Ratios a b) := coords n (N t)

structure Regular (o : Fin d) (K : Camera d n) (N : Ratios a b → Space n)
    (τ L : ℝ) : Prop where
  scale : 0 < τ
  large : 1 ≤ L
  room : 2*τ ≤ b-a
  short : τ*L*(2*L) ≤ 1/2
  slope : Cap K.slope L
  gain : ∀ t : Ratios a b, Cap (K.op t) L
  unit : ∀ t, ‖N t‖ = 1
  normal : ∀ t x, inner ℝ (N t) (K.op t x) = 0
  transverse : ∀ t x, Valid o x → τ ≤ |inner ℝ (N t) (K.slope x)|
  inverse : ∀ t, ∃ B : Space n →ₗ[ℝ] Space d, Cap B L ∧
    ∀ y, inner ℝ (N t) y = 0 → K.op t (B y) = y

variable {o : Fin d} {C : Θ → Camera d n} {θ : Θ} {N : Ratios a b → Space n}
  {A : V k →ₗ[ℝ] Space n}

theorem Regular.pos {K : Camera d n} (reg : Regular o K N τ L) : 0 < L := by linarith [reg.large]
theorem Regular.interval {K : Camera d n} (reg : Regular o K N τ L) : a < b := by
  linarith [reg.scale,reg.room]
theorem Regular.weak {K : Camera d n} (reg : Regular o K N τ L) : τ*L ≤ 1 := by
  have q := mul_le_mul_of_nonneg_left reg.large (mul_pos reg.scale reg.pos).le
  linarith [reg.short]

theorem prior (hab : a ≤ b) : (b-a)/2 ∈ radii o C a b ε k := by
  refine ⟨by linarith,0,fun _ => (a+b)/2,?_⟩
  rintro z t ⟨y,⟨⟨ha,hb⟩,_⟩,_⟩
  exact ⟨by linarith,by linarith⟩

theorem risk_le (h : r ∈ radii o C a b ε k) : risk o C a b ε k ≤ r :=
  csInf_le ⟨0,fun _ p => p.1⟩ h

theorem exact_obs (hε : 0 ≤ ε) {t : ℝ} (ht : t ∈ Set.Icc a b) {x : Space d}
    (hx : Valid o x) (θ : Θ) : Obs o C a b ε ((C θ).op t x) t :=
  ⟨ht,θ,x,hx,by simpa using hε⟩

theorem gap (ach : Can (Read (read A) (Obs o C a b ε)) r)
    {t h : ℝ} {y z : Space n} (hy : Obs o C a b ε y t) (hz : Obs o C a b ε z (t+h))
    (he : read A y = read A z) : |h| ≤ 2*r := by
  have c := (compressed_iff RealWindow.complete_real _ _ _).mp ach _ _ _ _ hy hz he
  exact abs_le.mpr ⟨by linarith [c.1],by linarith [c.2]⟩

theorem noise_lower (reg : Regular o (C θ) N τ L) (hε : 0 ≤ ε)
    (ach : Can (Read (read A) (Obs o C a b ε)) r) :
    τ*min 1 ε ≤ 2*r := by
  let h := τ*min 1 ε
  have hm := le_min zero_le_one hε
  have hp : 0 ≤ h := mul_nonneg reg.scale.le hm
  have hs : h ≤ τ := mul_le_of_le_one_right reg.scale.le (min_le_left _ _)
  let x := source o
  let y := (C θ).op a x
  have hy : Obs o C a b ε y a :=
    exact_obs hε ⟨le_rfl,reg.interval.le⟩ (source_valid o) θ
  have hz : Obs o C a b ε y (a+h) := by
    refine ⟨⟨by linarith,by linarith [reg.room]⟩,θ,x,source_valid o,?_⟩
    unfold y
    rw [shift,← sub_sub,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg hp]
    have m := reg.slope x
    rw [show ‖x‖ = 1 from source_norm o,mul_one] at m
    apply (mul_le_mul_of_nonneg_left m hp).trans
    rw [show h*L = τ*L*min 1 ε by unfold h; ring]
    exact (mul_le_of_le_one_left hm reg.weak).trans (min_le_right _ _)
  exact (abs_of_nonneg hp).symm.trans_le (gap ach hy hz rfl)

theorem toward {t u : ℝ} (ht : t ∈ Set.Icc a b) (h : |u| ≤ 1) (hp : 0 < τ)
    (room : 2*τ ≤ b-a) :
    ∃ σ : ℝ, |σ| = τ ∧ t+σ*u ∈ Set.Icc a b := by
  have box := abs_le.mp (show |τ*u| ≤ τ by
    rw [abs_mul,abs_of_pos hp];exact mul_le_of_le_one_right hp.le h)
  rcases le_total 0 (τ*u) with s|s <;> rcases le_total (t+τ) b with d|d
  · exact ⟨τ,abs_of_pos hp,by constructor <;> linarith [ht.1,box.2]⟩
  · exact ⟨-τ,by rw [abs_neg,abs_of_pos hp],by constructor <;> linarith [ht.2,box.2]⟩
  · exact ⟨-τ,by rw [abs_neg,abs_of_pos hp],by constructor <;> linarith [ht.1,box.1]⟩
  · exact ⟨τ,abs_of_pos hp,by constructor <;> linarith [ht.2,box.1]⟩

theorem hidden_lower (reg : Regular o (C θ) N τ L) (hε : 0 ≤ ε)
    (ach : Can (Read (read A) (Obs o C a b ε)) r)
    (t : Ratios a b) (p : Space n) (hz : read A p = 0) (hp : ‖p‖ ≤ 1) :
    τ * |inner ℝ (N t) p| ≤ 2*r := by
  let m := innerₗ (Space n) (N t)
  have hn : Cap m 1 := by
    intro y
    rw [Real.norm_eq_abs]
    simpa only [reg.unit] using abs_real_inner_le_norm (N t) y
  have bound : |m p| ≤ 1 := by simpa using (hn p).trans (by simpa using hp : 1*‖p‖ ≤ 1)
  obtain ⟨σ,hs,move⟩ := toward t.property bound reg.scale reg.room
  obtain ⟨B,hb,solve⟩ := reg.inverse t
  obtain ⟨w,hw,eq⟩ := Kernel.collide (t := t.val) (σ := σ) (read A) hz solve hb hn
    reg.slope reg.pos.le hp (by rw [hs];exact reg.short) parts (source_norm o).le
  have lit {z : Space d} (h : ‖z‖ ≤ 1) : Valid o (source o + plus z) :=
    add_light (source_valid o) (by rw [source_norm];norm_num : ‖source o‖+1 ≤ 2) h
  have g := gap ach (exact_obs hε t.property (lit hw) θ)
    (exact_obs hε move (lit (by rw [norm_neg];exact hw)) θ) eq
  rw [abs_mul,hs] at g
  exact g

#print axioms noise_lower
#print axioms hidden_lower
end
end Passive.Sensor
