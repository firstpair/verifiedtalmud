import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 21b:14. Rav Hisda restricts Rabbi Binyamin’s cited criterion to a white specimen.
MODEL: Track only when the stated bone criterion supports the ritual classification, comparing the unrestricted wording with the qualification. No inference about other grounds.
-/
namespace Talmud.TissueColorQualification
open Catalog

def test (v : Person) (r b c : Prop) := v=«rav-chisda» ∧ (b ∧ (r → c))

theorem criterion (b c : Prop) :
    test «rav-chisda» False b c ∧ ¬test «rav-chisda» True b c ↔ b ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (r c : Prop) :
    test «rav-chisda» r True c ∧ ¬test «rav-chisda» r False c ↔ ¬r ∨ c := by
  simp [test] at * <;> grind

end Talmud.TissueColorQualification
