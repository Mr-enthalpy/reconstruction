import Passive.LagDual

namespace Passive.MomentSplit.Jet
noncomputable section
open Filter Finset
open scoped Topology
variable {ι I : Type} [Fintype ι] [Fintype I] {i r : ι → ℕ} {l : List ℝ}

def admissible {J : Type} [Fintype J] (n : ℕ) (M : Table) (w y v : J → ℝ) :=
  Ensemble n M w y v ∧ (∀ j, v j ≤ 1/64) ∧ 1/2 ≤ ∑ j, w j ∧ (∑ j, w j) ≤ 2

def Sufficient (l : List ℝ) (i r : ι → ℕ) : Prop :=
  ∀ {J K : Type} [Fintype J] [Fintype K] {M N : Table} {w y v : J → ℝ} {W Y V : K → ℝ},
    admissible (2*l.length+4) M w y v → admissible (2*l.length+4) N W Y V →
    (∀ a, M (i a) (i a+r a) = N (i a) (i a+r a)) → (supported w v l ↔ supported W V l)

theorem small_weights (d w : I → ℝ) (pos : ∀ j, 0 < w j) (tot : ∑ j, w j = 1) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 < w j - t*d j) ∧
      1/2 ≤ t + ∑ j, (w j - t*d j) ∧ (t + ∑ j, (w j - t*d j)) ≤ 2 := by
  let f := fun t => t + ∑ j, (w j - t*d j)
  have cf : Continuous f := continuous_id.add (continuous_finset_sum _ fun j _ =>
    continuous_const.sub (continuous_id.mul continuous_const))
  have f0 : f 0 = 1 := by simp [f,tot]
  have c : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < w j - t*d j := by
    apply eventually_all.mpr
    intro j
    have g : Continuous (fun t => w j-t*d j) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    exact g.continuousAt.tendsto.eventually_const_lt (by simpa using pos j)
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), 1/2 < f t ∧ f t < 2 :=
    (cf.continuousAt.tendsto.eventually_const_lt (by rw [f0];norm_num)).and
      (cf.continuousAt.tendsto.eventually_lt_const (by rw [f0];norm_num))
  have eh : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,a,b,u,v⟩ := (eh.and ((c.and h).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,a,b,u.le,v.le⟩

omit [Fintype ι] in
theorem zero_out (h : Sufficient l i r) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    {w v y : I → ℝ} (pos : ∀ j, 0 < w j) (tot : ∑ j, w j = 1)
    (valid : ∀ j, v j ∈ l) (nodes : ∀ j, |y j| ≤ 1/2) {q : ℝ} (hq : |q| ≤ 1/2) :
    column i r 0 q ∉ LinearMap.range (fit i r v y) := by
  rintro ⟨⟨d,T⟩,eq⟩
  obtain ⟨t,ht,pw,lo,hi⟩ := small_weights d w pos tot
  let W : Unit ⊕ I → ℝ := Sum.elim (fun _ => t) (fun j => w j-t*d j)
  let Y : Unit ⊕ I → ℝ := Sum.elim (fun _ => q) y
  let V : Unit ⊕ I → ℝ := Sum.elim (fun _ => 0) v
  have inner (j) := p (v j) (valid j)
  have old : admissible (2*l.length+4) (observe w y v 0) w y v :=
    ⟨legal _ (fun j => (pos j).le) nodes (fun j => ⟨(inner j).1.le,by linarith [(inner j).2]⟩),
      fun j => (inner j).2.le,by rw [tot];norm_num,by rw [tot];norm_num⟩
  have x (j) : 0 ≤ V j ∧ V j ≤ 1/64 := by
    cases j with
    | inl j => norm_num [V]
    | inr j => exact ⟨(inner j).1.le,(inner j).2.le⟩
  have m : (∑ j, W j) = t + ∑ j, (w j-t*d j) := by simp [W,Fintype.sum_sum_type]
  have new : admissible (2*l.length+4) (observe W Y V (fun j => -t*T j)) W Y V := by
    refine ⟨legal _ ?_ ?_ (fun j => ⟨(x j).1,by linarith [(x j).2]⟩),fun j => (x j).2,
      by rwa [m],by rwa [m]⟩
    · rintro (j|j)
      · exact ht.le
      · exact (pw j).le
    · rintro (j|j)
      · exact hq
      · exact nodes j
  have same (a) : observe w y v 0 (i a) (i a+r a) =
      observe W Y V (fun j => -t*T j) (i a) (i a+r a) := by
    have e := congrFun eq a
    change (∑ j, d j * atom (v j) (y j) (i a) (i a+r a)) + T (r a) =
      atom 0 q (i a) (i a+r a) at e
    simp only [observe,W,Y,V,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique,Nat.add_sub_cancel_left,Pi.zero_apply,sub_mul,sum_sub_distrib,
      mul_assoc,← mul_sum]
    linarith only [congrArg (fun b => t*b) e]
  have zero : 0 ∈ l := (h old new same).mp (fun j _ => valid j) (.inl ()) ht
  exact lt_irrefl _ (p 0 zero).1

theorem required (b : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (sep : distinct i r) (h : Sufficient l i r) :
    ¬missing i r l.length ∧ (∀ q : ℝ, |q| ≤ 1/2 → column i r 0 q ∉ LinearMap.range
      (fit i r (fun j : Sites l => l.get j.1) (fun j => point j.2))) := by
  have first : ¬ missing i r l.length := by
    intro cut
    obtain ⟨M,N,w,W,Z,X,a,g,up,tot,lo,hi,u,v,eq⟩ := blind b nd k p sep cut
    have old : admissible (2*l.length+4) M w (fun j => point j.2) (fun j => l.get j.1) :=
      ⟨a,fun j => (p _ (List.get_mem _ _)).2.le,by rw [tot];norm_num,by rw [tot];norm_num⟩
    exact v ((h old ⟨g,up,lo,hi⟩ eq).mp u)
  let w := fun _ : Sites l => (Fintype.card (Sites l) : ℝ)⁻¹
  haveI : Nonempty (Sites l) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have nc : 0 < (Fintype.card (Sites l) : ℝ) := by exact_mod_cast Fintype.card_pos
  have pos (j) : 0 < w j := inv_pos.mpr nc
  have tot : (∑ j, w j) = 1 := by
    simp only [w,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ nc.ne']
  have nodes (j : Sites l) : |point j.2| ≤ 1/2 := by
    obtain ⟨c,d⟩ := grid j.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨first,fun _ hq => zero_out h p pos tot (fun j => List.get_mem l j.1) nodes hq⟩

theorem minimum (b : ∀ a, i a+r a < 2*l.length+4) (nd : l.Nodup)
    (k : 1 ≤ l.length) (p : ∀ u ∈ l, 0 < u ∧ u < 1/64)
    (sep : distinct i r) (h : Sufficient l i r) :
    5*l.length+6 ≤ Fintype.card ι ∧ (Fintype.card ι = 5*l.length+6 →
      ∃ d, Layout i r l.length d) := by
  obtain ⟨first,out⟩ := required b nd k p sep h
  by_cases cnt : Fintype.card ι ≤ 5*l.length+6
  · have s : safe l := fun u hu => ⟨(p u hu).1.le,by linarith [(p u hu).2]⟩
    have zero : 0 ∉ l := fun e => (lt_irrefl _) (p _ e).1
    obtain ⟨exactSize,layout⟩ := obstruction b nd s k zero sep first cnt _
      (out (-1/8) (by norm_num))
    exact ⟨exactSize.ge,fun _ => layout⟩
  · exact ⟨by omega,fun a => False.elim (cnt a.le)⟩

#print axioms minimum
end
end Passive.MomentSplit.Jet
