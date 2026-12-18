import Passive.Nominal

/-! Theorem 15 with universal constants, including the infimum over fixed linear readouts. -/
namespace Passive.Repair
open Core Satellite
noncomputable section

def dot (a x : Vec) : ℕ → ℝ
  | 0 => 0
  | j+1 => dot a x j + a j * x j

def readout {k : ℕ} (d : ℕ) (A : Fin k → Vec) (x : Vec) (j : Fin k) :=
  dot (A j) x (d+1)

theorem linear_kernel {k : ℕ} (d : ℕ) (A : Fin k → Vec) :
    Homogeneous (readout d A) := by
  intro f g p q c same he
  funext j
  have eq (n : ℕ) : dot (A j) p n - dot (A j) q n =
      c*(dot (A j) f n - dot (A j) g n) := by
    induction n with
    | zero => simp [dot]
    | succ n ih =>
      simp only [dot]
      have h := congrArg (fun z => A j n*z) (he n)
      dsimp only at h
      linarith
  have a : dot (A j) f (d+1) = dot (A j) g (d+1) := congrFun same j
  unfold readout
  rw [← sub_eq_zero,eq,a,sub_self,mul_zero]

def radii (d k : ℕ) (a b left right l ε : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ A : Fin k → Vec,
    Can (Read (readout d A) (Joint d a b left right l ε)) r}

def risk (d k : ℕ) (a b left right l ε : ℝ) : ℝ :=
  sInf (radii d k a b left right l ε)

variable {d k : ℕ} {a b η Δ θ l ε left right r : ℝ}

theorem prior (hab : a ≤ b) : (b-a)/2 ∈ radii d k a b left right l ε := by
  refine ⟨by linarith,fun _ _ => 0,fun _ => (a+b)/2,?_⟩
  rintro z t ⟨y,⟨ht,_⟩,_⟩
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem risk_le (h : r ∈ radii d k a b left right l ε) :
    risk d k a b left right l ε ≤ r :=
  csInf_le ⟨0,fun _ p => p.1⟩ h

theorem oracle_lower (hd : 2 ≤ d) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hw : 0 ≤ Δ) (hi : η+Δ ≤ 1/64) (hθ : Band η (η+Δ) θ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε) :
    min (risk d k a b θ θ l 0 + ε + Δ) (b-a) / 27 ≤ risk d k a b η (η+Δ) l ε := by
  apply le_csInf (show (radii d k a b η (η+Δ) l ε).Nonempty from ⟨_,prior hab.le⟩)
  rintro r ⟨hr,A,ach⟩
  have c := combined_lower _ hd ha hab hb hn hw hi hl hu he ach
  have fixed := restrict_state _ hθ ach
  have m : risk d k a b θ θ l 0 ≤ r := by
    apply risk_le
    obtain ⟨D,good⟩ := fixed
    refine ⟨hr,A,D,?_⟩
    rintro z t ⟨y,⟨ht,p,x,hp,hx,n,tail⟩,eq⟩
    exact good z t ⟨y,⟨ht,p,x,hp,hx,le_trans n (by nlinarith : (0:ℝ)*0 ≤ ε*ε),tail⟩,eq⟩
  rcases le_total (ε+Δ) (b-a) with lo|hi'
  · rw [min_eq_left lo] at c
    have p := min_le_left (risk d k a b θ θ l 0 + ε + Δ) (b-a)
    linarith
  · rw [min_eq_right hi'] at c
    have p := min_le_right (risk d k a b θ θ l 0 + ε + Δ) (b-a)
    linarith

theorem oracle_upper (hd : 2 ≤ d) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hw : 0 ≤ Δ) (hi : η+Δ ≤ 1/64) (hθ : Band η (η+Δ) θ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε) :
    risk d k a b η (η+Δ) l ε ≤ 1024*(risk d k a b θ θ l 0 + ε + Δ) := by
  let J := risk d k a b η (η+Δ) l ε
  have q : J/1024 - ε - Δ ≤ risk d k a b θ θ l 0 := by
    apply le_csInf (show (radii d k a b θ θ l 0).Nonempty from ⟨_,prior hab.le⟩)
    rintro r ⟨hr,A,nom⟩
    have hg : 0 ≤ 2*ε+9*(η+Δ-η) := by linarith
    have ach := nominal_bound (by omega : 0 < d) ha hb (hn.trans hθ.1) (hθ.2.trans hi)
      hl hu hg (linear_kernel d A) nom
    have joint := transfer _ ha hb hn hθ hl hu he ach
    have h : J ≤ max (64*(2*ε+9*(η+Δ-η))) (1024*r) :=
      risk_le ⟨le_trans (by positivity) (le_max_right _ _),A,joint⟩
    have up : J ≤ 1024*(r+ε+Δ) := h.trans (max_le (by linarith) (by linarith))
    linarith
  unfold J at q
  linarith

theorem theorem15 (hd : 2 ≤ d) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hw : 0 ≤ Δ) (hi : η+Δ ≤ 1/64) (hθ : Band η (η+Δ) θ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε) :
    let S := min (risk d k a b θ θ l 0 + ε + Δ) (b-a)
    let J := risk d k a b η (η+Δ) l ε
    S / 27 ≤ J ∧ J ≤ 1024*S := by
  refine ⟨oracle_lower hd ha hab hb hn hw hi hθ hl hu he,?_⟩
  have capped : risk d k a b η (η+Δ) l ε ≤ (b-a)/2 := risk_le (prior hab.le)
  rcases le_total (risk d k a b θ θ l 0 + ε + Δ) (b-a) with h|h
  · rw [min_eq_left h]
    exact oracle_upper hd ha hab hb hn hw hi hθ hl hu he
  · rw [min_eq_right h]
    linarith

/-- The original fixed-interval formulation (31). -/
theorem equation31 (hd : 2 ≤ d) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/4)
    (hn : 0 ≤ η) (hw : 0 ≤ Δ) (hi : η+Δ ≤ 1/64) (hθ : Band η (η+Δ) θ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (he : 0 ≤ ε) :
    let U := min 1 (risk d k a b θ θ l 0 + ε + Δ)
    let J := risk d k a b η (η+Δ) l ε
    (b-a)*U / 27 ≤ J ∧ J ≤ 1024*U := by
  have p := theorem15 (k := k) hd ha hab hb hn hw hi hθ hl hu he
  let T := risk d k a b θ θ l 0 + ε + Δ
  have hr : 0 ≤ risk d k a b θ θ l 0 :=
    le_csInf ⟨_,prior hab.le⟩ (fun _ h => h.1)
  have hT : 0 ≤ T := by unfold T; linarith
  have left : (b-a)*min 1 T ≤ min T (b-a) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_right 1 T) (by linarith : 0 ≤ b-a)).trans
        (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(b-a)) hT])
    · simpa using mul_le_mul_of_nonneg_left (min_le_left 1 T) (by linarith : 0 ≤ b-a)
  have right : min T (b-a) ≤ min 1 T :=
    le_min ((min_le_right _ _).trans (by linarith)) (min_le_left _ _)
  exact ⟨(div_le_div_of_nonneg_right left (by norm_num : (0:ℝ) ≤ 27)).trans p.1,
    p.2.trans (mul_le_mul_of_nonneg_left right (by norm_num))⟩

#print axioms equation31
#print axioms linear_kernel
#print axioms oracle_lower
#print axioms oracle_upper
#print axioms theorem15
end
end Passive.Repair
