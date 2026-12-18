import Passive.Widths
import Passive.Sharp

namespace Passive.Leak
noncomputable section
open Finset Boundary
variable {n : ℕ} {η z c : ℝ}

def atN (v : V n) (j : ℕ) := if h : j < n then v ⟨j,h⟩ else 0
def Normal (η z : ℝ) (b v : V n) :=
  (atN v 1 - z*atN v 0 + η*dot v b = 0) ∧
  (∀ j, j+2 < n → atN v (j+2) - z*atN v (j+1) + η*atN v j = 0)

def A (η z : ℝ) (b : V n) := 1 + η*dot (prev n η z) b
def B (η z : ℝ) (b : V n) := η*dot (ray n η z) b

theorem basis_pair (hn : 2 ≤ n) (η z : ℝ) (b v : V n) :
    Normal η z b v ↔ ∃ a d : ℝ, v = a • ray n η z + d • prev n η z ∧
      a*B η z b + d*A η z b = 0 := by
  have valAt {a d : ℝ} (hv : v = a • ray n η z + d • prev n η z) (j : ℕ) (h : j < n) :
      atN v j = a*p η z (j+1) + d*p η z j := by
    simp [hv,atN,h,ray,prev]
  have edgeEq {a d : ℝ} (hv : v = a • ray n η z + d • prev n η z) :
      atN v 1 - z*atN v 0 + η*dot v b = a*B η z b + d*A η z b := by
    have g : dot v b = a*dot (ray n η z) b + d*dot (prev n η z) b := by
      simp only [dot,hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intros; ring
    rw [valAt hv 0 (by omega),valAt hv 1 (by omega),g]
    simp only [p,B,A]; ring
  constructor
  · rintro ⟨e,r⟩
    let a := atN v 0
    let d := atN v 1-z*a
    have f (j : ℕ) (hj : j < n) : atN v j = a*p η z (j+1) + d*p η z j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        match j with
        | 0 => simp [p,a]
        | 1 => simp only [p]; unfold d; ring
        | j+2 =>
          have h := r j hj
          rw [ih (j+1) (by omega) (by omega),ih j (by omega) (by omega)] at h
          simp only [p] at h ⊢
          linarith
    have hv : v = a • ray n η z + d • prev n η z := by
      funext j
      simpa [atN,j.isLt] using f j j.isLt
    exact ⟨a,d,hv,(edgeEq hv).symm.trans e⟩
  · rintro ⟨a,d,hv,e⟩
    refine ⟨(edgeEq hv).trans e,?_⟩
    intro j hj
    rw [valAt hv (j+2) hj,valAt hv (j+1) (by omega),valAt hv j (by omega)]
    simp only [p]; ring

theorem image (η z : ℝ) (b : V n) :
    T η b (ray n η z) = A η z b • ray n η z + (-B η z b) • prev n η z := by
  funext i
  rw [transform]
  simp only [A,B,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mix,ray,prev,dot]
  ring

theorem classification (hn : 2 ≤ n) (η z : ℝ) (b : V n)
    (h : T η b (ray n η z) ≠ 0) (v : V n) :
    Normal η z b v ↔ ∃ r : ℝ, v = r • T η b (ray n η z) := by
  rw [basis_pair hn,image]
  constructor
  · rintro ⟨a,d,hv,e⟩
    have choose : ∃ r : ℝ, a = r*A η z b ∧ d = r*(-B η z b) := by
      by_cases g : A η z b = 0
      · have f : B η z b ≠ 0 := by
          intro f; apply h; rw [image,g,f]; simp
        rw [g,mul_zero,add_zero] at e
        exact ⟨d/(-B η z b),by rw [g,mul_zero]; exact (mul_eq_zero.mp e).resolve_right f,
          (div_mul_cancel₀ d (neg_ne_zero.mpr f)).symm⟩
      · refine ⟨a/A η z b,(div_mul_cancel₀ a g).symm,?_⟩
        rw [div_mul_eq_mul_div,eq_div_iff g]; linarith
    obtain ⟨r,rfl,rfl⟩ := choose
    exact ⟨r,by rw [smul_add,smul_smul,smul_smul,hv]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r*A η z b,r*(-B η z b),by rw [smul_add,smul_smul,smul_smul],by ring⟩

theorem unique_normal (hn : 2 ≤ n) (b : V n) (z : ℝ) (hi : η^2 < 1)
    (hc : 0 ≤ c) (ht : c < 1) (h : η^2 * E b ≤ c^2 * (1-η^2)) :
    T η b (ray n η z) ≠ 0 ∧
    ∀ v, Normal η z b v ↔ ∃ r : ℝ, v = r • T η b (ray n η z) := by
  have ne : T η b (ray n η z) ≠ 0 := by
    intro eq
    have inj := (asEquiv (sub_pos.mpr ht) (perturb b hi hc h)).1
    have f := inj (eq.trans (map_zero (T η b)).symm)
    have a := congrFun f ⟨0,by omega⟩
    simp [ray,p] at a
  exact ⟨ne,classification hn η z b ne⟩

theorem two_normals {C : ℝ} (hη : 0 < η) (hi : η < 1) (hc : 1-η^2 < C) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : V (2*m), η^2 * E b < C ∧
      Normal η 0 b (ray (2*m) η 0) ∧ Normal η 0 b (prev (2*m) η 0) ∧
      ∀ a d : ℝ, a • ray (2*m) η 0 + d • prev (2*m) η 0 = 0 → a = 0 ∧ d = 0 := by
  obtain ⟨m,hm,_,b,_,h,_,_,f,g⟩ := sharp hη hi hc
  have hn : 2 ≤ 2*m := by omega
  refine ⟨m,hm,b,h,(basis_pair hn ..).mpr ⟨1,0,by simp,by simp [B,g]⟩,
    (basis_pair hn ..).mpr ⟨0,1,by simp,by simp [A,f]⟩,?_⟩
  intro a d eq
  have u := congrFun eq ⟨0,by omega⟩
  have v := congrFun eq ⟨1,by omega⟩
  simp [ray,prev,p] at u v
  exact ⟨u,v⟩

#print axioms basis_pair
#print axioms unique_normal
#print axioms two_normals
end
end Passive.Leak
