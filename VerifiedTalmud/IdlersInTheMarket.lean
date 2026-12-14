import VerifiedTalmud.Catalog
/-! 51b:6–8. He bears the stringencies of the place he left and of the place he reached. An onlooker takes him for one of the many idlers in the market. -/
namespace Talmud.IdlersInTheMarket
open Catalog

def paragraph6 : List String := ["אלא", "ממקום", "שאין", "עושין", "למקום", "שעושין", "אל", "ישנה", "אדם", "מפני", "המחלוקת", "ונעביד", "הא", "אמרת", "נותנין", "עליו", "חומרי", "מקום", "שהלך", "לשם", "וחומרי", "מקום", "שיצא", "משם"]
def paragraph7 : List String := ["אמר", "אביי", "ארישא", "רבא", "אמר", "לעולם", "אסיפא", "והכי", "קאמר", "אין", "בזו", "מפני", "שינוי", "המחלוקת", "מאי", "קא", "אמרת", "הרואה", "אומר", "מלאכה", "אסורה", "מימר", "אמרי", "כמה", "בטלני", "הוי", "בשוקא"]
def paragraph8 : List String := ["א\"ל", "רב", "ספרא", "לרבי", "אבא", "כגון", "אנן", "דידעינן", "בקביעא", "דירחא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayWork (originForbids destinationForbids : Bool) := !originForbids && !destinationForbids
abbrev looksLikeDissent (onlyIdle : Bool) := !onlyIdle

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 27).take 2 = ["רבא", "אמר"]) else
  if p = «rav-safra» then decide ((words.drop 52).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-abba» then decide ((words.drop 54).take 2 = ["לרבי", "אבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 10 = ["נותנין", "עליו", "חומרי", "מקום", "שהלך", "לשם", "וחומרי", "מקום", "שיצא", "משם"]) ∧
    (mayWork a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 47).take 4 = ["כמה", "בטלני", "הוי", "בשוקא"]) ∧
    (looksLikeDissent i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IdlersInTheMarket
