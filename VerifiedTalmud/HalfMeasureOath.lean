import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21b:11-12. Reish Lakish identifies two readings of a subthreshold oath, one explicit and one relying on Rabbi Akiva.
MODEL: Compare the stated routes for a specified half measure or an unqualified oath. Do not exclude other explanations in the preceding discussion.
-/
namespace Talmud.HalfMeasureOath
open Catalog

def test (v : Person) (akiva explicit : Prop) := (v=«rabbi-shimon-b-lakish» ∧ ¬akiva ∧ explicit) ∨ (v=«rabbi-akiva» ∧ akiva ∧ ¬explicit)

theorem routes (a e : Prop) :
    test «rabbi-shimon-b-lakish» a e ∨ test «rabbi-akiva» a e ↔ (a ↔ ¬e) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem inverse (a : Prop) :
    test «rabbi-shimon-b-lakish» a True ↔ ¬test «rabbi-akiva» a False := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.HalfMeasureOath
