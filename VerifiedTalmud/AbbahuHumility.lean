import VerifiedTalmud.Catalog
/-! 40a:7–8. The flags record that the remark was passed on and that the hearer is humble. Rabbi Abbahu’s reply shows the second. Rabbi Abbahu pointed to Rabbi Abba of Akko, who had many creditors. The model records only the choice and the yielding. -/
namespace Talmud.AbbahuHumility
open Catalog

def paragraph7 : List String := ["ומאי", "עינוותנותיה", "דרבי", "אבהו", "דאמרה", "לה", "דביתהו", "דאמוריה", "דרבי", "אבהו", "לדביתיה", "דרבי", "אבהו", "הא", "דידן", "לא", "צריך", "ליה", "לדידך", "והאי", "דגחין", "וזקיף", "עליה", "יקרא", "בעלמא", "הוא", "דעביד", "ליה", "אזלא", "דביתהו", "ואמרה", "ליה", "לרבי", "אבהו", "אמר", "לה", "ומאי", "נפקא", "ליך", "מינה", "מיני", "ומיניה", "יתקלס", "עילאה"]
def paragraph8 : List String := ["ותו", "רבי", "אבהו", "אימנו", "רבנן", "עליה", "לממנייה", "ברישא", "כיון", "דחזיה", "לר'", "אבא", "דמן", "עכו", "דנפישי", "ליה", "בעלי", "חובות", "אמר", "להו", "איכא", "רבה"]

def words : List String := paragraph7 ++ paragraph8
abbrev offended (told humble : Bool) := told && !humble
abbrev appointedFirst (chosen yields : Bool) := chosen && !yields

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 1 = ["אבהו"]) else
  if p = «rabbi-abba-from-acre» then decide ((words.drop 55).take 3 = ["אבא", "דמן", "עכו"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abba-from-acre» = true ∧
     (words.drop 13).take 6 = ["הא", "דידן", "לא", "צריך", "ליה", "לדידך"]) ∧
    (offended true h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abba-from-acre» = true ∧
     (words.drop 47).take 5 = ["אימנו", "רבנן", "עליה", "לממנייה", "ברישא"] ∧
     (words.drop 64).take 2 = ["איכא", "רבה"]) ∧
    (appointedFirst true y = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.AbbahuHumility
