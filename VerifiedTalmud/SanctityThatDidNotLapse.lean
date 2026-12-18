import VerifiedTalmud.Catalog
/-! 4b:15–19. The first flag says whether the firstborn was sanctified in Egypt, the second whether the ruling follows Rabbi Yohanan. The firstborn sanctified in Egypt kept their sanctity and served in the Tabernacle. -/
namespace Talmud.SanctityThatDidNotLapse
open Catalog

def paragraph15 : List String := ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "בן", "שנה", "בר", "מיעבד", "עבודה", "הוא"]
def paragraph16 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה"]
def paragraph17 : List String := ["הכי", "קא", "קשיא", "ליה", "אי", "אמרת", "בשלמא", "דלא", "פסיק", "קדושתייהו", "הנך", "דמעיקרא", "נמי", "לא", "פקעא", "קדושתייהו", "אלא", "אי", "אמרת", "דפסק", "קדושתייה", "הנך", "דמעיקרא", "נמי", "פקעא", "ליה", "קדושתייהו"]
def paragraph18 : List String := ["ואידך", "דקדוש", "קדוש", "דלא", "קדוש", "לא", "קדוש"]
def paragraph19 : List String := ["איתיביה", "אותו", "היום", "שהוקם", "המשכן", "קרבו", "להם", "בישראל", "נדרים", "ונדבות", "חטאות", "ואשמות", "בכורות", "ומעשרות", "הכי", "נמי", "באותן", "שיצאו", "ממצרים", "ומינה", "אותו", "היום", "הוא", "דקרוב", "מיכן", "ואילך", "לא", "קרוב"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev sanctified2228 (inEgypt yochanan : Bool) := inEgypt || yochanan

theorem textualCase  :
    ((words.drop 45).take 7 = ["ואידך", "דקדוש", "קדוש", "דלא", "קדוש", "לא", "קדוש"]) ∧
    (sanctified2228 true false = true ∧ sanctified2228 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    ((words.drop 0).take 13 = ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "בן", "שנה", "בר", "מיעבד", "עבודה", "הוא"]) ∧
    (sanctified2228 true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SanctityThatDidNotLapse
