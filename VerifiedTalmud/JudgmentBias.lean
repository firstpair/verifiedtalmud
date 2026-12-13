import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 105b:5. Rava compares bribery to identification with a litigant. Rav Pappa excludes friends and enemies from judgment.
MODEL: Track only the blind spots each statement mentions. A missing indicator is not a certification of impartiality.
-/
namespace Talmud.JudgmentBias
open Catalog

def test (v : Person) (paid loved hated : Prop) := if v=«rava» then paid else loved ∨ hated

theorem distinct (p l h : Prop) :
    (test «rav-pappa» p l h ∧ ¬test «rava» p l h) ↔ ¬p ∧ (l ∨ h) := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem safe (p l h : Prop) :
    (¬test «rava» p l h ∧ ¬test «rav-pappa» p l h) ↔ ¬p ∧ ¬l ∧ ¬h := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

end Talmud.JudgmentBias
