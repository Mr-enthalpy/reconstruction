import Passive.Collision

/-! An erased mandatory coordinate creates a collision between two
legal finite ensembles with opposite answers to the support question. -/
namespace Passive.MomentSplit.Jet
noncomputable section
open Finset Filter
open scoped Topology
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I]
  {i r : ι → ℕ} {v y w : I → ℝ} {l : List ℝ}

def observe (w y v : I → ℝ) (T : ℕ → ℝ) : Table :=
  fun i j => (∑ a, w a*atom (v a) (y a) i j) + T (j-i)

theorem legal {n : ℕ} (T : ℕ → ℝ) (p : ∀ j, 0 ≤ w j)
    (z : ∀ j, |y j| ≤ 1/2) (x : ∀ j, 0 ≤ v j ∧ v j ≤ 1/4) :
    Ensemble n (observe w y v T) w y v :=
  ⟨p,z,x,T,fun i r _ => by simp [observe]⟩

abbrev Mix (I : Type) := Unit ⊕ I ⊕ I ⊕ I
def combine (u : ℝ) (a b c : I → ℝ) : Mix I → ℝ :=
  Sum.elim (fun _ => u) (Sum.elim a (Sum.elim b c))

theorem mass (u : ℝ) (a b c : I → ℝ) :
    (∑ j, combine u a b c j) = u + ∑ j, (a j+b j+c j) := by
  simp [Fintype.sum_sum_type,combine,sum_add_distrib,add_assoc]

theorem hidden (b : ∀ a, i a+r a < 2*l.length+4)
    (nd : l.Nodup) (s : safe l) (k : 1 ≤ l.length) (p : 0 ∉ l)
    (z : κ → ℝ) (inj : Function.Injective z) (cnt : 4*l.length+7 ≤ Fintype.card κ)
    (sites : ∀ u ∈ l, ∀ j, ∃ t, v t = u ∧ y t = z j)
    (sep : distinct i r) (cut : missing i r l.length)
    (pos : ∀ j, 0 < w j) (unit : ∑ j, w j = 1)
    (valid : ∀ j, v j ∈ l) (nodes : ∀ j, |y j| ≤ 1/2)
    {upper : ℝ} (up : upper ≤ 1/4) (interior : ∀ j, 0 < v j ∧ v j < upper)
    {u q : ℝ} (off : u ∉ l) (hu : 0 ≤ u ∧ u ≤ upper) (hq : |q| ≤ 1/2)
    (S : ℕ → ℝ) :
    ∃ (M N : Table) (W Z X : Mix I → ℝ),
      Ensemble (2*l.length+4) M w y v ∧ Ensemble (2*l.length+4) N W Z X ∧
      (∀ j, X j ≤ upper) ∧ (1/2 ≤ ∑ j, W j) ∧ ((∑ j, W j) ≤ 2) ∧
      supported w v l ∧ ¬supported W X l ∧ ∀ a, M (i a) (i a+r a) = N (i a) (i a+r a) := by
  have ex := erased_collision b nd s k p z inj cnt sites sep cut pos unit interior u q
  have eh : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ok⟩ := (eh.and (ex.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨T,a,g,c,_,bd,lo,hi,eq⟩ := ok ht
  let W := combine (t^2) a g c
  let Z := combine q y y y
  let X := combine u (fun j => v j + t) (fun j => v j - t) v
  have ww : ∀ j, 0 < W j := by
    rintro (j|j|j|j)
    · exact pow_pos ht _
    · exact (bd j).1
    · exact (bd j).2.1
    · exact (bd j).2.2.1
  have zz : ∀ j, |Z j| ≤ 1/2 := by
    rintro (j|j|j|j)
    · exact hq
    all_goals exact nodes j
  have xx : ∀ j, 0 ≤ X j ∧ X j ≤ upper := by
    rintro (j|j|j|j)
    · exact hu
    · exact ⟨add_nonneg (interior j).1.le ht.le,(bd j).2.2.2.2.le⟩
    · exact ⟨(bd j).2.2.2.1.le,(sub_le_self (v j) ht.le).trans (interior j).2.le⟩
    · exact ⟨(interior j).1.le,(interior j).2.le⟩
  refine ⟨observe w y v S,observe W Z X (fun j => T j + S j),W,Z,X,
    legal _ (fun j => (pos j).le) nodes (fun j => s _ (valid j)),
    legal _ (fun j => (ww j).le) zz (fun j => ⟨(xx j).1,(xx j).2.trans up⟩),
    fun j => (xx j).2,?_,?_,fun j _ => valid j,?_,?_⟩
  · rwa [show (∑ j, W j) = _ from mass (t^2) a g c]
  · rwa [show (∑ j, W j) = _ from mass (t^2) a g c]
  · exact fun d => off (d (.inl ()) (ww _))
  intro h
  have e := eq h
  simp only [sum_add_distrib] at e
  simp [observe,W,Z,X,combine,Fintype.sum_sum_type]
  linarith only [e]

#print axioms hidden
end
end Passive.MomentSplit.Jet
