import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 13b:9-11. The report from Rabbi Elazar applying the rule to Shabbat is relocated from barley to wheat after the examples of Rav and Rabbi Hiyya.
MODEL: Let b and w indicate the two completed collective preparations, one at a time or jointly. Test whether the selected clause itself supports an objection, not every possible prohibition.
-/
namespace Talmud.BarleyClauseTransfer
open Catalog

def test (v : Person) (u b w : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((u ∧ b) ∨ (¬u ∧ w))

theorem criterion (b w : Prop) :
    test «rabbi-elazar-b-pedat» True b w ∧ ¬test «rabbi-elazar-b-pedat» False b w ↔ b ∧ ¬w := by
  simp [test] at * <;> grind

theorem boundary (b w : Prop) :
    (test «rabbi-elazar-b-pedat» True b w ↔ test «rabbi-elazar-b-pedat» False b w) ↔ (b ∧ w ∨ ¬b ∧ ¬w) := by
  simp [test] at * <;> grind

end Talmud.BarleyClauseTransfer
