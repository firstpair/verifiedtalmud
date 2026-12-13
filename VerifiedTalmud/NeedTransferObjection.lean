import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 81b:3. Rav Pappi generalizes from Resh Lakish’s permission. The objection distinguishes use for a need.
MODEL: Compare transfer on similarity alone with transfer preserving necessity. Exclude detachment.
-/
namespace Talmud.NeedTransferObjection
open Catalog

def test (v : Person) (s n : Prop) := v=«rabbi-shimon-b-lakish» ∧ s ∧ n ∨ v=«rav-pappi» ∧ s

theorem criterion (s n : Prop) :
    test «rav-pappi» s n ∧ ¬test «rabbi-shimon-b-lakish» s n ↔ s ∧ ¬n := by
  simp [test,«rabbi-shimon-b-lakish»,«rav-pappi»] at * <;> grind

theorem boundary (s : Prop) :
    test «rabbi-shimon-b-lakish» s True ∧ ¬test «rabbi-shimon-b-lakish» s False ↔ test «rav-pappi» s False := by
  simp [test,«rabbi-shimon-b-lakish»,«rav-pappi»] at * <;> grind

end Talmud.NeedTransferObjection
