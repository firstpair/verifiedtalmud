import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 7a:25. Rabbi Akiva’s offering inference faces two counterexamples to a universal rule from karet.
MODEL: Preserve the asserted result for the case discussed. Both comparison cases lack the offering. Test whether the inference must be restricted in each.
-/
namespace Talmud.KaretRuleCounterexamples
open Catalog

def test (v : Person) (p b c : Prop) := v=«rabbi-akiva» ∧ ((p → ¬b ∧ ¬c))

theorem criterion (b c : Prop) :
    test «rabbi-akiva» False b c ∧ ¬test «rabbi-akiva» True b c ↔ b ∨ c := by
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    test «rabbi-akiva» p b False ∧ ¬test «rabbi-akiva» p b True ↔ p ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.KaretRuleCounterexamples
