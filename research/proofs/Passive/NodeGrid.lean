import Passive.NodeProfile

namespace Passive.Nodes
noncomputable section
open Real Finset
variable {n : ℕ} {x : ℝ}

/-- Either convention at the endpoint of a quantile interval. -/
def Prefix (n : ℕ) (x : ℝ) (p : Fin n → ℝ) :=
  ∀ j, (p j = 0 ∧ x ≤ (j.val:ℝ)+1/2) ∨ (p j = 1 ∧ (j.val:ℝ)+1/2 ≤ x)

theorem prefix_error (p : Fin n → ℝ) (hx : 0 ≤ x) (hn : x ≤ n)
    (h : Prefix n x p) : |(∑ i, p i)-x| ≤ 1/2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero] at hn
    rw [show x = 0 by linarith]
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    push_cast at hn
    rcases h (Fin.last n) with ⟨e,g⟩|⟨e,g⟩
    · rw [e,add_zero]
      simp only [Fin.val_last] at g
      by_cases u : x ≤ n
      · exact ih (fun i => p i.castSucc) u (fun i => h i.castSucc)
      have all (i : Fin n) : p i.castSucc = 1 := by
        rcases h i.castSucc with ⟨_,q⟩|⟨r,_⟩
        · change x ≤ (i.val:ℝ)+1/2 at q
          have : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
          linarith
        · exact r
      simp only [all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      rw [abs_le]
      constructor <;> linarith
    · rw [e]
      simp only [Fin.val_last] at g
      have all (i : Fin n) : p i.castSucc = 1 := by
        rcases h i.castSucc with ⟨_,q⟩|⟨r,_⟩
        · change x ≤ (i.val:ℝ)+1/2 at q
          have : (i.val:ℝ) < n := by exact_mod_cast i.isLt
          linarith
        · exact r
      simp only [all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      rw [abs_le]
      constructor <;> linarith

/-- A disk cuts a parameter interval or a wrapping interval. Endpoints
may independently include or exclude a midpoint. Positions use mass units. -/
def ArcSample (n : ℕ) (hit : Fin n → ℝ) (prob : ℝ) :=
  0 ≤ prob ∧ prob ≤ 1 ∧ ∃ a b : ℝ, ∃ p q : Fin n → ℝ,
    0 ≤ a ∧ a ≤ n ∧ 0 ≤ b ∧ b ≤ n ∧ Prefix n a p ∧ Prefix n b q ∧
    (((n:ℝ)*prob = b-a ∧ ∀ i, hit i = q i-p i) ∨
     ((n:ℝ)*prob = n-(b-a) ∧ ∀ i, hit i = 1-(q i-p i)))

theorem discrepancy {hit : Fin n → ℝ} (h : ArcSample n hit x) :
    |(∑ i, hit i)-n*x| ≤ 1 := by
  obtain ⟨_,_,a,b,p,q,ha,ua,hb,ub,hp,hq,g⟩ := h
  have l := abs_le.mp (prefix_error p ha ua hp)
  have r := abs_le.mp (prefix_error q hb ub hq)
  rcases g with ⟨e,g⟩|⟨e,g⟩
  · simp only [g,sum_sub_distrib,e,abs_le]
    constructor <;> linarith
  · simp only [g,sum_sub_distrib,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,abs_le]
    constructor <;> linarith

theorem extra {hit : Fin (n+1) → ℝ} (h : ArcSample (n+1) hit x) :
    |(∑ i, hit i)-n*x| ≤ 2 := by
  have g := abs_le.mp (discrepancy h)
  push_cast at g
  rw [abs_le]
  constructor <;> linarith [h.1,h.2.1]

#print axioms discrepancy
#print axioms extra
end
end Passive.Nodes
