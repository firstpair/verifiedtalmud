import VerifiedTalmud.Catalog
/-! 19a:12. Index elapsed rainfall periods from one to three. In uninterrupted drought, the opening two mark requests for rain and the third triggers the fasting stage. Rav Yehuda’s next answer reads the mishna as describing a shortage beginning with the first period and continuing through all three. The case of damaged crops is separate. -/
namespace Talmud.AskingForRainBeforeFasting
open Catalog

def words : List String := ["גמ׳", "סדר", "תעניות", "האלו", "האמור", "ברביעה", "ראשונה", "ורמינהי", "רביעה", "ראשונה", "ושניה", "לשאול", "שלישית", "להתענות"]

abbrev asking930 (period : Nat) := period = 1 ∨ period = 2
abbrev fast930 (period : Nat) := period = 3

theorem textualCase (p : Nat) :
    ((words.drop 8).take 6 = ["רביעה", "ראשונה", "ושניה", "לשאול", "שלישית", "להתענות"]) ∧
    (1 ≤ p → p ≤ 3 → (asking930 p ↔ ¬ fast930 p)) := by
  refine ⟨by decide, ?_⟩
  unfold asking930 fast930
  omega

theorem consequence (p : Nat) :
    ((words.drop 1).take 6 = ["סדר", "תעניות", "האלו", "האמור", "ברביעה", "ראשונה"]) ∧
    (p = 1 → asking930 p ∧ ¬ fast930 p) := by
  refine ⟨by decide, ?_⟩
  unfold asking930 fast930
  omega

end Talmud.AskingForRainBeforeFasting
