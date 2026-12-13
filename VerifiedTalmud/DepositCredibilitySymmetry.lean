import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 3:4:3. Rabbi Jonah questions whether changing the speaker can determine acceptance without specifying the form of the claim.
MODEL: Test a credibility distinction a for one speaker and s for the other against the two proposed answers. With an own-produce claim both fail, with a named tither both pass. Assume the comparison is only between those alternatives.
-/
namespace Talmud.DepositCredibilitySymmetry
open Catalog

def test (v : Person) (k a s : Prop) := v=«rabbi-yonah» ∧ ((k → a ∧ s) ∧ (¬k → ¬a ∧ ¬s))

theorem criterion (k a s : Prop) (q : test «rabbi-yonah» k a s) :
    (a ↔ s) ∧ ¬test «rabbi-yonah» k a (¬s) := by
  simp [test] at * <;> grind

theorem boundary (k a s : Prop) (q : test «rabbi-yonah» k a s) :
    test «rabbi-yonah» (¬k) (¬a) (¬s) ∧ (a ↔ k) := by
  simp [test] at * <;> grind

end Talmud.DepositCredibilitySymmetry
