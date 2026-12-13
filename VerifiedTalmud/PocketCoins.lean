import VerifiedTalmud.Catalog

namespace Talmud.PocketCoins
open Catalog
set_option autoImplicit false

/-! SOURCE 16b:22–23. MODELING extra retrieval rather than mere
mismatch. The coin example has multiple attributions. -/
def cited (p : Person) (want got : Nat) :=
  (p = «rava» ∨ p = «rav-chisda») ∧ want = 3 ∧ got = 2

theorem asymmetric (p : Person) (a b : Nat) (k : cited p a b) :
    a-b = 1 ∧ b-a = 0 ∧ ((p = «rava» ∨ p = «rav-chisda») ∧ b < a) := by
  rcases k with ⟨h,rfl,rfl⟩
  exact ⟨rfl,rfl,h,by decide⟩

theorem not_discrepancy :
    ¬∃ f : Nat → Prop, ∀ a b, cited «rava» a b →
       f ((a-b)+(b-a)) ∧ ¬f ((b-a)+(a-b)) := by
  rintro ⟨f,h⟩
  have q := h 3 2 ⟨Or.inl rfl,rfl,rfl⟩
  exact q.2 q.1

theorem extra_draw (need got extra : Nat) :
    need ≤ got+extra ↔ need-got ≤ extra := by omega

/-! MODEL hypothetical effort scores. Assume a common threshold only
to test what that hypothesis requires of the cited examples. -/
def includes (cost : Person → Nat) (threshold : Nat) :=
  threshold ≤ cost «mar-b-ravina» ∧ threshold ≤ cost «rava»

theorem common_threshold (cost : Person → Nat) (dropCost : Nat) :
    (∃ t, dropCost < t ∧ includes cost t) ↔
      dropCost < cost «mar-b-ravina» ∧ dropCost < cost «rava» := by
  unfold includes
  constructor
  · rintro ⟨t,k⟩
    omega
  · intro h
    exact ⟨dropCost+1,by omega⟩

theorem ranking_unfixed (n : Nat) :
    ∃ cost, includes cost 1 ∧ cost «rava» = cost «mar-b-ravina» + n := by
  refine ⟨fun p => if p = «rava» then 1+n else 1,?_⟩
  simp [includes,show «mar-b-ravina» ≠ «rava» by decide]

end Talmud.PocketCoins
