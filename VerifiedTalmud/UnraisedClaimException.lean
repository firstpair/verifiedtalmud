import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29a:30-31. Ḥama reports from Ḥiyya’s lecture the exception to judicial supplementation for the inciter.
MODEL: Test whether a defense gets stated by the party or supplied by the court in the stated categories. Leave its merits aside.
-/
namespace Talmud.UnraisedClaimException
open Catalog

def test (v : Person) (teacher : Person) (raised capital exceptionCase : Prop) := v=«rabbi-hama-b-r-hanina» ∧ teacher=«rabbi-chiyya-b-abba» ∧ (raised ∨ capital ∧ ¬exceptionCase)

theorem criterion (r c : Prop) :
    test «rabbi-hama-b-r-hanina» «rabbi-chiyya-b-abba» r c False ∧ ¬test «rabbi-hama-b-r-hanina» «rabbi-chiyya-b-abba» r c True ↔ c ∧ ¬r := by
  simp [test,«rabbi-hama-b-r-hanina»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (c e : Prop) :
    test «rabbi-hama-b-r-hanina» «rabbi-chiyya-b-abba» True c e ∧ ¬test «rabbi-hama-b-r-hanina» «rabbi-chiyya-b-abba» False c e ↔ ¬c ∨ e := by
  simp [test,«rabbi-hama-b-r-hanina»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.UnraisedClaimException
