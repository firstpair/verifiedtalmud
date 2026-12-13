import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 111b:7. Rav Ahadvoi asks whether Rabbi Meir’s test turns on one-handed undoing or lack of tightness.
MODEL: Let the selector choose the one-hand explanation. Compare exemptions without deciding the unresolved case or treating exemption as permission.
-/
namespace Talmud.BowExemptionDilemma
open Catalog

def test (v w : Person) (h t s : Prop) := v=«rav-ahadvoi-brother-of-mar-aha» ∧ w=«rabbi-meir» ∧ (s ∧ h ∨ ¬s ∧ ¬t)

theorem criterion (h t : Prop) :
    (test «rav-ahadvoi-brother-of-mar-aha» «rabbi-meir» h t True ↔ test «rav-ahadvoi-brother-of-mar-aha» «rabbi-meir» h t False) ↔ (h ↔ ¬t) := by
  simp [test,«rav-ahadvoi-brother-of-mar-aha»,«rabbi-meir»] at * <;> grind

theorem boundary (h t : Prop) :
    test «rav-ahadvoi-brother-of-mar-aha» «rabbi-meir» h t True ∧ ¬test «rav-ahadvoi-brother-of-mar-aha» «rabbi-meir» h t False ↔ h ∧ t := by
  simp [test,«rav-ahadvoi-brother-of-mar-aha»,«rabbi-meir»] at * <;> grind

end Talmud.BowExemptionDilemma
