import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 15b:5-8. Rava’s meal-selection rationale needs an added neglect concern to explain the same timing as Rav Ashi’s rationale.
MODEL: Assume a suitable portion is available. Test eve versus festival preparation, toggling the additional decree for Rava’s explanation alone.
-/
namespace Talmud.EruvNeglectQualification
open Catalog

def test (v : Person) (e n : Prop) := v=«rava» ∧ (n → e) ∨ v=«rav-ashi» ∧ e

theorem criterion (e n : Prop) :
    test «rava» e n ∧ ¬test «rav-ashi» e n ↔ ¬e ∧ ¬n := by
  simp [test,«rava»,«rav-ashi»] at * <;> grind

theorem boundary (n : Prop) :
    ((test «rava» True n ↔ test «rav-ashi» True n) ∧ (test «rava» False n ↔ test «rav-ashi» False n)) ↔ n := by
  simp [test,«rava»,«rav-ashi»] at * <;> grind

end Talmud.EruvNeglectQualification
