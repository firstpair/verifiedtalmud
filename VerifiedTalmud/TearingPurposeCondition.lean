import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 13:3:2. The discussion before Rabbi Abba invokes Rabbi Shimon’s need for the thing itself in a challenge about tearing.
MODEL: Test a liability argument based on the obligation to tear while imposing direct need as a necessary condition. Represent the proposed transfer from fulfillment to liability hypothetically, not as an accepted rule.
-/
namespace Talmud.TearingPurposeCondition
open Catalog

def test (v : Person) (l n f : Prop) := v=«shimon-bar-yochai» ∧ ((l → n) ∧ (f → l))

theorem criterion (l n f : Prop) (h : test «shimon-bar-yochai» l n f) (q : ¬n) :
    ¬l ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (l n f : Prop) :
    test «shimon-bar-yochai» l n False ∧ ¬test «shimon-bar-yochai» l n f ↔ f ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.TearingPurposeCondition
