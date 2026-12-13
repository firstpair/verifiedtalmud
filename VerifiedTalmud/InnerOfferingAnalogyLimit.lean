import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 46b:2-3. Rabbi Shimon’s external altar restriction for piggul raises an analogy rejected for impurity.
MODEL: Test the two grounds for otherwise eligible offerings with e usual edibility and a external altar service. Hold unrelated conditions fixed and specialize the impurity inclusion to the cited inner offerings.
-/
namespace Talmud.InnerOfferingAnalogyLimit
open Catalog

def test (v : Person) (u e a : Prop) := v=«shimon-bar-yochai» ∧ (e ∧ (u → a))

theorem criterion (e a : Prop) :
    test «shimon-bar-yochai» False e a ∧ ¬test «shimon-bar-yochai» True e a ↔ e ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (u e : Prop) :
    test «shimon-bar-yochai» u e True ∧ ¬test «shimon-bar-yochai» u e False ↔ u ∧ e := by
  simp [test] at * <;> grind

end Talmud.InnerOfferingAnalogyLimit
