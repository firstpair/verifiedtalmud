import VerifiedTalmud.Catalog
/-! 47a:12–13. The flags record sanctification of the bread and its release for eating. This is the status stated for Rabbi’s view according to both Abaye and Rava. -/
namespace Talmud.ShavuotLambsSprinkling
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "ר'", "שמואל", "בר", "רב", "יצחק", "מר'", "חייא", "בר", "אבא", "כבשי", "עצרת", "ששחטן", "לשמן", "וזרק", "דמן", "שלא", "לשמן", "אותו", "הלחם", "מהו", "באכילה"]
def paragraph13 : List String := ["אליבא", "דמאן", "אי", "אליבא", "דר'", "אלעזר", "בר'", "שמעון", "האמר", "זריקה", "היא", "דמקדשא", "אי", "אליבא", "דרבי", "בין", "לאביי", "בין", "לרבא", "קדוש", "ואינו", "ניתר", "הוא"]

def words : List String := paragraph12 ++ paragraph13
abbrev eaten (sanctified permitted : Bool) := sanctified && permitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 3).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 8).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «abaye» then decide ((words.drop 39).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 41).take 1 = ["לרבא"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["ששחטן", "לשמן", "וזרק", "דמן", "שלא", "לשמן"]) ∧
    (eaten s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 4 = ["קדוש", "ואינו", "ניתר", "הוא"]) ∧
    (eaten s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShavuotLambsSprinkling
