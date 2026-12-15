import VerifiedTalmud.Catalog
/-! 108b:10. Model the translation’s taper by comparing widths alone. The argument makes no structural engineering claim. For a positive base recover the initial width from the one-cubit top and the difference. -/
namespace Talmud.TheTaperAtTheTopOfTheArk
open Catalog

def words : List String := ["(בראשית", "ו,", "טז)", "ואל", "אמה", "תכלנה", "מלמעלה", "דבהכי", "[הוא]", "דקיימא"]

abbrev narrowing64 (base top : Nat) := top < base
abbrev difference64 (base : Nat) := base - 1

theorem textualCase (b : Nat) :
    ((words.drop 3).take 4 = ["ואל", "אמה", "תכלנה", "מלמעלה"]) ∧
    (narrowing64 b 1 ↔ 2 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold narrowing64
  omega

theorem consequence (b : Nat) :
    ((words.drop 4).take 6 = ["אמה", "תכלנה", "מלמעלה", "דבהכי", "[הוא]", "דקיימא"]) ∧
    (0 < b → difference64 b + 1 = b) := by
  refine ⟨by decide, ?_⟩
  unfold difference64
  omega

end Talmud.TheTaperAtTheTopOfTheArk
