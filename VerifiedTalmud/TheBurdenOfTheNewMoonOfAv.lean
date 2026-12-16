import VerifiedTalmud.Catalog
/-! 31b:1. The rule here concerns the coincidence of the new moon of Av and Shabbat. Other readings are outside its scope. The second term represents having to determine which harsh decree to impose. The compound burden adds that deliberation to sin itself. -/
namespace Talmud.TheBurdenOfTheNewMoonOfAv
open Catalog

def words : List String := ["ראש", "חדש", "אב", "שחל", "להיות", "בשבת", "מפטירין", "(ישעיהו", "א,", "יד)", "חדשיכם", "ומועדיכם", "שנאה", "נפשי", "היו", "עלי", "לטורח", "מאי", "היו", "עלי", "לטורח", "אמר", "הקב\"ה", "לא", "דיין", "להם", "לישראל", "שחוטאין", "לפני", "אלא", "שמטריחין", "אותי", "לידע", "איזו", "גזירה", "קשה", "אביא", "עליהם"]

abbrev reading701 (av newMoon sabbath : Bool) := av && newMoon && sabbath
abbrev burden701 (sin sentence : Bool) := sin && sentence

theorem textualCase (a n s : Bool) :
    ((words.drop 0).take 7 = ["ראש", "חדש", "אב", "שחל", "להיות", "בשבת", "מפטירין"]) ∧
    (reading701 a n s = true ↔ a = true ∧ n = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 23).take 15 = ["לא", "דיין", "להם", "לישראל", "שחוטאין", "לפני", "אלא", "שמטריחין", "אותי", "לידע", "איזו", "גזירה", "קשה", "אביא", "עליהם"]) ∧
    (burden701 true d ≠ burden701 true false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheBurdenOfTheNewMoonOfAv
