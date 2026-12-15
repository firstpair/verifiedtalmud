import VerifiedTalmud.Catalog
/-! 59a:12–13. The first flag marks Rabbi Yoḥanan’s view, the second a betrothal effected by money placed in her hand. Rabbi Yoḥanan: one statement cancels another, so she may retract; Reish Lakish: she may not. Money given into the woman’s hand is like a deed, and speech does not cancel a deed. -/
namespace Talmud.RetractingWithinThirtyDays
open Catalog

def paragraph12 : List String := ["לא", "בא", "אחר", "וקידשה", "וחזרה", "בה", "מהו", "ר'", "יוחנן", "אמר", "חוזרת", "אתי", "דיבור", "ומבטל", "דיבור", "ריש", "לקיש", "אמר", "אינה", "חוזרת", "לא", "אתי", "דיבור", "ומבטל", "דיבור"]
def paragraph13 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "ביטל", "אם", "עד", "שלא", "תרם", "ביטל", "אין", "תרומתו", "תרומה", "והא", "הכא", "דדיבור", "ודיבור", "הוא", "וקאתי", "דיבור", "ומבטל", "דיבור", "שאני", "נתינת", "מעות", "ליד", "אשה", "דכי", "מעשה", "דמו", "ולא", "אתי", "דיבור", "ומבטל", "מעשה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayRetract (yochananView moneyGiven : Bool) : Bool := yochananView && !moneyGiven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["אתי", "דיבור", "ומבטל", "דיבור"]) ∧
    (mayRetract true false = true ∧ mayRetract false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 48).take 8 = ["שאני", "נתינת", "מעות", "ליד", "אשה", "דכי", "מעשה", "דמו"]) ∧
    (mayRetract y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.RetractingWithinThirtyDays
