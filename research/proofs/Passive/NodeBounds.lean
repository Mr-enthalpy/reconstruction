import Passive.NodeDual

namespace Passive.Nodes
noncomputable section
open Leak Arc Finset Polynomial Real
variable {n k m : ℕ} {B r U : ℝ} {E : Set ℝ}

def achieves (E : Set ℝ) (A : V k →ₗ[ℝ] V n) (r : ℝ) :=
  0 ≤ r ∧ ∀ t ∈ E, ∃ a, len (Long.powers n t - A a) ≤ r

def best (E : Set ℝ) (k n : ℕ) := sInf {r | ∃ A : V k →ₗ[ℝ] V n, achieves E A r}
def fixed (E : Set ℝ) (n : ℕ) (s : Fin k → ℝ) := sInf {r | achieves E (synthesis n s) r}

theorem lower {s : Fin (k+1) → ℝ} {q : Fin m → ℂ}
    (hn : n = k+1+m) (hv : Function.Injective (nodes s q))
    (hs : ∀ i, s i ∈ E) (hb : 0 < B)
    (h : ∀ i θ, ‖(cardP (nodes s q) (.inl i)).eval (unitCircle θ)‖ ≤ B)
    {A : V k →ₗ[ℝ] V n} (fit : achieves E A r) :
    1/(((k:ℝ)+1)*B) ≤ r := by
  let P := fun i => cardP (nodes s q) (.inl i)
  let T := fun i => functional n (P i)
  have deg (i) : (P i).natDegree < n := by
    rw [show P i = Lagrange.basis univ (nodes s q) (.inl i) from rfl,
      Lagrange.natDegree_basis hv.injOn (mem_univ _)]
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  have delta (i j) : T i (Long.powers n (s j)) = if i = j then 1 else 0 := by
    unfold T
    rw [pair (deg i)]
    change ((Lagrange.basis univ (nodes s q) (.inl i)).eval (nodes s q (.inl j))).re = _
    split
    · subst j
      rw [Lagrange.eval_basis_self hv.injOn (mem_univ _),Complex.one_re]
    · rename_i ne
      rw [Lagrange.eval_basis_of_ne (fun e => ne (Sum.inl.inj e)) (mem_univ _),Complex.zero_re]
  choose v approx using fun i => fit.2 (s i) (hs i)
  obtain ⟨a,j,ha,hj,mx⟩ := dependence v
  have eq : ∑ i, a i * T j (Long.powers n (s i)-A (v i)) = a j := by
    have z : ∑ i, a i * T j (A (v i)) = 0 := by
      have p := congrArg (fun z => T j (A z)) ha
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using p
    simp only [map_sub,mul_sub,sum_sub_distrib,z,sub_zero,delta]
    simp
  have lim (i) : |a i*T j (Long.powers n (s i)-A (v i))| ≤ |a j| * (B*r) := by
    rw [abs_mul]
    exact mul_le_mul (mx i) ((dual_norm (deg j) (h j) _).trans
      (mul_le_mul_of_nonneg_left (approx i) hb.le)) (abs_nonneg _) (abs_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hj
  calc
    _ = |∑ i, a i*T j (Long.powers n (s i)-A (v i))| := by rw [eq,mul_one]
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => lim i))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Arbitrary two node sets. The external nodes are never readouts. -/
theorem certificate {s : Fin k → ℝ} {q : Fin (m+1) → ℂ}
    {y : Fin (k+1) → ℝ} {p : Fin m → ℂ} (hn : n = k+1+m)
    (xinj : Function.Injective (nodes s q)) (yinj : Function.Injective (nodes y p))
    (unit : ∀ i, ‖q i‖ = 1) (inside : ∀ i, y i ∈ E) (hu : 0 ≤ U) (hb : 0 < B)
    (u : ∀ t ∈ E, ∀ j, ‖(cardP (nodes s q) (.inr j)).eval (-(t:ℂ))‖ ≤ U)
    (v : ∀ i θ, ‖(cardP (nodes y p) (.inl i)).eval (unitCircle θ)‖ ≤ B) :
    1/(((k:ℝ)+1)*B) ≤ best E k n ∧ best E k n ≤ fixed E n s ∧
    fixed E n s ≤ ((m:ℝ)+1)*(√(n:ℝ)*U) := by
  have g : achieves E (synthesis n s) (((m:ℝ)+1)*(√(n:ℝ)*U)) := by
    refine ⟨by positivity,fun t ht => ?_⟩
    simpa using upper (n := n) (by omega) xinj unit t (u t ht)
  have b : BddBelow {r | ∃ A : V k →ₗ[ℝ] V n, achieves E A r} :=
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩
  refine ⟨le_csInf ⟨_,_,g⟩ ?_,le_csInf ⟨_,g⟩ ?_,csInf_le ⟨0,fun _ h => h.1⟩ g⟩
  · rintro r ⟨A,h⟩
    exact lower hn yinj inside hb v h
  · intro r h
    exact csInf_le b ⟨_,h⟩

#print axioms lower
#print axioms certificate
end
end Passive.Nodes
