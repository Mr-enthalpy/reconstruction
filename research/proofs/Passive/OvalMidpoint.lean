import Passive.OvalCayley

namespace Passive.Ellipse.Rim
noncomputable section
open Real Set
variable {I J L : Rim}

theorem box {I : Rim} (x : I.X) : Box x.val :=
  ⟨I.lo.trans x.property.1,x.property.2.trans I.hi⟩

def Bridge (I J L : Rim) :=
  cayley L.a ^ 2 ≤ cayley I.a * cayley J.a ∧
  cayley I.b * cayley J.b ≤ cayley L.b ^ 2

theorem interpolate (h : Bridge I J L) (x : I.X) (y : J.X) :
    ∃ z : L.X, cayley z.val ^ 2 = cayley x.val * cayley y.val := by
  have c : ContinuousOn (fun t => cayley t ^ 2) (Icc L.a L.b) := by
    unfold cayley
    exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t ht => ne_of_gt (by linarith [ht.2,L.hi])).pow 2
  have le (M : Rim) (s : M.X) : 1 ≤ cayley M.a ∧ cayley M.a ≤ cayley s.val ∧
      cayley s.val ≤ cayley M.b :=
    ⟨cayley_one ⟨M.lo,M.ab.le.trans M.hi⟩,
    (cayley_le ⟨M.lo,M.ab.le.trans M.hi⟩ (box s)).mpr s.property.1,
    (cayley_le (box s) ⟨M.lo.trans M.ab.le,M.hi⟩).mpr s.property.2⟩
  obtain ⟨a,b,d⟩ := le I x
  obtain ⟨e,f,g⟩ := le J y
  obtain ⟨t,ht,r⟩ := intermediate_value_Icc L.ab.le c
    (show cayley x.val * cayley y.val ∈ Icc (cayley L.a ^ 2) (cayley L.b ^ 2) from
      ⟨h.1.trans (mul_le_mul b f (by linarith) (by linarith)),
      (mul_le_mul d g (by linarith) (by linarith)).trans h.2⟩)
  exact ⟨⟨t,ht⟩,r⟩

theorem ordered {x u : I.X} {y v : J.X} {z w : L.X}
    (a : x ≤ u) (b : y ≤ v)
    (s : cayley z.val ^ 2 = cayley x.val * cayley y.val)
    (t : cayley w.val ^ 2 = cayley u.val * cayley v.val) :
    z ≤ w ∧ radius x.val u.val * radius y.val v.val ≤ radius z.val w.val ^ 2 := by
  have l (M : Rim) (p : M.X) := zero_lt_one.trans_le (cayley_one (box p))
  have m : z.val ≤ w.val := by
    apply (cayley_le (box z) (box w)).mp
    have e := mul_le_mul ((cayley_le (box x) (box u)).mpr a)
      ((cayley_le (box y) (box v)).mpr b) (l J y).le (l I u).le
    nlinarith [l L w]
  have r (M : Rim) (p q : M.X) (h : p ≤ q) : Box (radius p.val q.val) := by
    obtain ⟨f,g⟩ := radius_range (box p).1 (show p.val ≤ q.val from h) (box q).2
    exact ⟨f,g.trans (box q).2⟩
  refine ⟨m,radial_mean (r I x u a) (r J y v b) (r L z w m) ?_⟩
  rw [cayley_radius (box z) (box w) m,cayley_radius (box x) (box u) a,
    cayley_radius (box y) (box v) b,div_pow,s,t,div_mul_div_comm]

#print axioms ordered
end
end Passive.Ellipse.Rim
