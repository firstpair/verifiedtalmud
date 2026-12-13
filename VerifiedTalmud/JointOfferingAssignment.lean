import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 7b:10. Rabbi Yose distinguishes the two claimants present together from those who went separately.
MODEL: Represent the joint offering as reaching the one liable person whichever of the two she is. A selection covers a set of candidates. Model the reason joint presentation can remove uncertainty.
-/
namespace Talmud.JointOfferingAssignment
open Catalog

def test (v : Person) (a b x : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((x ∧ a ∨ ¬x ∧ b))

theorem criterion (a b : Prop) :
    test «rabbi-yose-b-chalafta» a b True ∧ test «rabbi-yose-b-chalafta» a b False ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b x : Prop) (q : test «rabbi-yose-b-chalafta» a b x) (h : ¬(a ∧ b)) :
    ¬test «rabbi-yose-b-chalafta» a b (¬x) ∧ (x ↔ a) := by
  simp [test] at * <;> grind

end Talmud.JointOfferingAssignment
