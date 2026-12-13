import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:12:6. Rabbi Zeira challenges the thirty-day report associated with Rav Huna. The reply restricts its scope to undisclosed cases.
MODEL: Treat this as an argument internal to the narrative only. Hebrew reads Ukva bar Aha for the respondent, English Jacob bar Aha. No biological inference.
-/
namespace Talmud.PublicityQualification
open Catalog

def test (v : Person) (p : Prop) (d : Nat) := v=«rav-zera» ∧ 30<d ∨ v=«rav-huna» ∧ (p ∨ d≤30)

theorem criterion (p : Prop) (d : Nat) :
    test «rav-zera» p d ∧ test «rav-huna» p d ↔ p ∧ 30<d := by
  simp [test,«rav-zera»,«rav-huna»] at * <;> grind

theorem boundary (d : Nat) :
    test «rav-huna» True d ∧ ¬test «rav-huna» False d ↔ 30<d := by
  simp [test,«rav-zera»,«rav-huna»] at * <;> grind

end Talmud.PublicityQualification
