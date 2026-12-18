import Passive.Layout
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Polynomial
variable {ι I : Type} [Fintype ι] [Fintype I] {l : List ℝ}

def column (i r : ι → ℕ) (u z : ℝ) (a : ι) := atom u z (i a) (i a+r a)

def fit (i r : ι → ℕ) (v y : I → ℝ) : ((I → ℝ) × (ℕ → ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun p a := (∑ j, p.1 j * column i r (v j) (y j) a) + p.2 (r a)
  map_add' := by
    intro a b
    ext t
    simp [add_mul,sum_add_distrib]
    ring
  map_smul' := by
    intro a b
    ext t
    simp [mul_add,mul_sum,mul_assoc]

theorem dual (i r : ι → ℕ) (v y : I → ℝ) (Y : ι → ℝ)
    (out : Y ∉ LinearMap.range (fit i r v y)) :
    ∃ c : ι → ℝ, stationary r c ∧ (∀ j, (∑ a, c a * column i r (v j) (y j) a) = 0) ∧
      (∑ a, c a * Y a) ≠ 0 := by
  classical
  obtain ⟨f,nz,h⟩ := Submodule.exists_le_ker_of_notMem out
  let e : ι → ι → ℝ := fun a b => if a = b then 1 else 0
  let c := fun a => f (e a)
  have form (u : ι → ℝ) : (∑ a, c a * u a) = f u := by
    have dec : (∑ a, u a • e a) = u := by
      ext a
      simp [Finset.sum_apply,e,mul_ite]
    calc
      _ = f (∑ a, u a • e a) := by simp [map_sum,c,mul_comm]
      _ = _ := congrArg f dec
  refine ⟨c,?_,?_,by rwa [form]⟩
  · intro T
    rw [form _]
    apply LinearMap.mem_ker.mp
    apply h
    exact ⟨(0,T),by ext; simp [fit]⟩
  · intro j
    rw [form _]
    apply LinearMap.mem_ker.mp
    apply h
    exact ⟨(fun a => if j = a then 1 else 0,0),by ext; simp [fit,ite_mul]⟩

theorem response (i r : ι → ℕ) (c : ι → ℝ) (m : ℕ) (b : ∀ a, 2*i a+r a < m)
    (v z : ℝ) :
    (∑ a, c a * column i r v z a) = ∑ s ∈ range m, eval v (score i r c s) * center v z s := by
  simp only [score_eval]
  exact collect v z i r c m b

theorem high_score {F : ℕ → ℝ[X]} {m : ℕ} (h : parity F m)
    {w : ℕ → ℝ} (out : (∑ j ∈ range m, eval 0 (F j) * w j) ≠ 0) :
    ∃ t, 2 ≤ t ∧ t < m ∧ eval 0 (F t) ≠ 0 := by
  by_contra! bad
  apply out
  apply sum_eq_zero
  intro j hj
  have z : eval 0 (F j) = 0 := by
    by_contra q
    have v := mem_range.mp hj
    obtain ⟨u,b,ne,p,t⟩ := pair h v q
    have f : j < 2 := by by_contra! a; exact q (bad j a v)
    exact t (bad u (by omega) b)
  rw [z,zero_mul]

theorem obstruction {i r : ι → ℕ} (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (sep : distinct i r) (first : ¬missing i r l.length)
    (cnt : Fintype.card ι ≤ 5*l.length+6)
    (q : ℝ) (out : column i r 0 q ∉ LinearMap.range
      (fit i r (fun j : Sites l => l.get j.1) (fun j => point j.2))) :
    Fintype.card ι = 5*l.length+6 ∧ ∃ d, Layout i r l.length d := by
  obtain ⟨c,st,z,h⟩ := dual _ _ _ _ _ out
  have f (a : ι) : 2*i a+r a < 4*l.length+7 := by have := b a; omega
  rw [response i r c _ f] at h
  have par := scores_parity i r c f st
  obtain ⟨t,hi,u,nz⟩ := high_score par h
  have wide (j : ℕ) (hj : j < 4*l.length+7) (_ : 2 ≤ j) (e : eval 0 (score i r c j) ≠ 0) :
      l.length+1 ≤ (positions r (j+2)).card := by
    refine many nd s k p st ?_ e
    intro v hv
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hv
    have eq (j : Nodes l) := z (a,j)
    simp only [response i r c _ f] at eq
    exact unmix (@point l) grid_inj (l.get a) _ (by simp [Nodes] :
      4*l.length+7 ≤ Fintype.card (Nodes l)) eq j hj
  have w := classify first sep b cnt k st par wide hi u nz
  exact ⟨w.1,t+2,w.2⟩

#print axioms obstruction
end
end Passive.MomentSplit.Jet
