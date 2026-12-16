import Correction210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000


/-- A 3-multiset either reduces by a field/top equation or has an inverse pairing row. -/
lemma cancel {m : M} (h : Ok m 2) (fh : ∀ i s, Multiset.card s ≤ 3 → m (i ::ₘ i ::ₘ i ::ₘ s) = m (i ::ₘ s))
    (th : ∀ s, Multiset.card s ≤ 4 → m (e ::ₘ e ::ₘ s) = m s) (s : MS) (hs : s.card = 3) : j (delta m) s = -j m s := by

  have vanish (s t : MS) (le : t.card ≤ 2)
      (same : ∀ g : MS, g.card ≤ 3 → m (g+s) = m (g+t)) : j m s = 0 := by
    have g (u v w : I) : m (u ::ₘ v ::ₘ w ::ₘ s)=m (u ::ₘ v ::ₘ w ::ₘ t) := by
      simpa using same (u ::ₘ v ::ₘ w ::ₘ 0) (by simp)
    have l (u : I) : m (u ::ₘ s)=m (u ::ₘ t) := by
      simpa using same (u ::ₘ 0) (by simp)
    unfold j; simp only [g,l];exact h.cubic t le
  have fx (i : I) : j m (i ::ₘ i ::ₘ i ::ₘ 0) = 0 := by
    apply vanish _ (i ::ₘ 0) (by simp)
    intro g hg;rw [add_comm g,add_comm g];simp only [Multiset.cons_add,zero_add]
    exact fh i g hg
  have ex (i : I) : j m (i ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
    apply vanish _ (i ::ₘ 0) (by simp)
    intro g hg; rw [Multiset.cons_swap i e,Multiset.cons_swap i e,add_comm g,add_comm g]
    simp only [Multiset.cons_add,zero_add]
    exact th _ (by simp;omega)
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp hs
  cases x <;> cases y <;> cases z
  · rw [show ({a,a,a} : MS) = (a ::ₘ a ::ₘ a ::ₘ 0) by decide]
    rw [raaa, fx,neg_zero]
  · exact raab m
  · exact raac m
  · exact raad m
  · exact raae m
  · rw [show ({a,b,a} : MS) = (a ::ₘ a ::ₘ b ::ₘ 0) by decide]
    exact raab m
  · exact rabb m
  · exact rabc m
  · exact rabd m
  · exact rabe m
  · rw [show ({a,c,a} : MS) = (a ::ₘ a ::ₘ c ::ₘ 0) by decide]
    exact raac m
  · rw [show ({a,c,b} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · exact racc m
  · exact racd m
  · exact race m
  · rw [show ({a,d,a} : MS) = (a ::ₘ a ::ₘ d ::ₘ 0) by decide]
    exact raad m
  · rw [show ({a,d,b} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({a,d,c} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · exact radd m
  · exact rade m
  · rw [show ({a,e,a} : MS) = (a ::ₘ a ::ₘ e ::ₘ 0) by decide]
    exact raae m
  · rw [show ({a,e,b} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({a,e,c} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({a,e,d} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({a,e,e} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({b,a,a} : MS) = (a ::ₘ a ::ₘ b ::ₘ 0) by decide]
    exact raab m
  · rw [show ({b,a,b} : MS) = (a ::ₘ b ::ₘ b ::ₘ 0) by decide]
    exact rabb m
  · rw [show ({b,a,c} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({b,a,d} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({b,a,e} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({b,b,a} : MS) = (a ::ₘ b ::ₘ b ::ₘ 0) by decide]
    exact rabb m
  · rw [show ({b,b,b} : MS) = (b ::ₘ b ::ₘ b ::ₘ 0) by decide]
    rw [rbbb, fx,neg_zero]
  · exact rbbc m
  · exact rbbd m
  · exact rbbe m
  · rw [show ({b,c,a} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({b,c,b} : MS) = (b ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rbbc m
  · exact rbcc m
  · exact rbcd m
  · exact rbce m
  · rw [show ({b,d,a} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({b,d,b} : MS) = (b ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rbbd m
  · rw [show ({b,d,c} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · exact rbdd m
  · exact rbde m
  · rw [show ({b,e,a} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({b,e,b} : MS) = (b ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rbbe m
  · rw [show ({b,e,c} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({b,e,d} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({b,e,e} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({c,a,a} : MS) = (a ::ₘ a ::ₘ c ::ₘ 0) by decide]
    exact raac m
  · rw [show ({c,a,b} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({c,a,c} : MS) = (a ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact racc m
  · rw [show ({c,a,d} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({c,a,e} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({c,b,a} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({c,b,b} : MS) = (b ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rbbc m
  · rw [show ({c,b,c} : MS) = (b ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact rbcc m
  · rw [show ({c,b,d} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({c,b,e} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({c,c,a} : MS) = (a ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact racc m
  · rw [show ({c,c,b} : MS) = (b ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact rbcc m
  · rw [show ({c,c,c} : MS) = (c ::ₘ c ::ₘ c ::ₘ 0) by decide]
    rw [rccc, fx,neg_zero]
  · exact rccd m
  · exact rcce m
  · rw [show ({c,d,a} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({c,d,b} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({c,d,c} : MS) = (c ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rccd m
  · exact rcdd m
  · exact rcde m
  · rw [show ({c,e,a} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({c,e,b} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({c,e,c} : MS) = (c ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rcce m
  · rw [show ({c,e,d} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({c,e,e} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({d,a,a} : MS) = (a ::ₘ a ::ₘ d ::ₘ 0) by decide]
    exact raad m
  · rw [show ({d,a,b} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({d,a,c} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({d,a,d} : MS) = (a ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact radd m
  · rw [show ({d,a,e} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({d,b,a} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({d,b,b} : MS) = (b ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rbbd m
  · rw [show ({d,b,c} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({d,b,d} : MS) = (b ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rbdd m
  · rw [show ({d,b,e} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({d,c,a} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({d,c,b} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({d,c,c} : MS) = (c ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rccd m
  · rw [show ({d,c,d} : MS) = (c ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rcdd m
  · rw [show ({d,c,e} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({d,d,a} : MS) = (a ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact radd m
  · rw [show ({d,d,b} : MS) = (b ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rbdd m
  · rw [show ({d,d,c} : MS) = (c ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rcdd m
  · rw [show ({d,d,d} : MS) = (d ::ₘ d ::ₘ d ::ₘ 0) by decide]
    rw [rddd, fx,neg_zero]
  · exact rdde m
  · rw [show ({d,e,a} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({d,e,b} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({d,e,c} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({d,e,d} : MS) = (d ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rdde m
  · rw [show ({d,e,e} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,a,a} : MS) = (a ::ₘ a ::ₘ e ::ₘ 0) by decide]
    exact raae m
  · rw [show ({e,a,b} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({e,a,c} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({e,a,d} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({e,a,e} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({e,b,a} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({e,b,b} : MS) = (b ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rbbe m
  · rw [show ({e,b,c} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({e,b,d} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({e,b,e} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({e,c,a} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({e,c,b} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({e,c,c} : MS) = (c ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rcce m
  · rw [show ({e,c,d} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({e,c,e} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({e,d,a} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({e,d,b} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({e,d,c} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({e,d,d} : MS) = (d ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rdde m
  · rw [show ({e,d,e} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,e,a} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({e,e,b} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({e,e,c} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({e,e,d} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,e,e} : MS) = (e ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [reee, fx,neg_zero]

end Sect210.Grid
end
