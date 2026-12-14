import VerifiedTalmud.Catalog
/-! 19b:6–7. The flags mark going to greet a king of Israel, a king of the nations, and a coffin with a handbreadth of space. Kings of the nations count as well, so that he may learn to tell them apart. The catalog has two Tannaim named Rabbi Elazar ben Tzadok; the priest who greeted kings is taken to be the first. By Torah law a coffin with a handbreadth of space blocks the impurity; without it, leaping is not allowed for any king. -/
namespace Talmud.LeapingOverCoffinsForKings
open Catalog

def paragraph6 : List String := ["ת\"ש", "דאמר", "ר'", "אלעזר", "בר", "צדוק", "מדלגין", "היינו", "על", "גבי", "ארונות", "של", "מתים", "לקראת", "מלכי", "ישראל", "ולא", "לקראת", "מלכי", "ישראל", "בלבד", "אמרו", "אלא", "אפי'", "לקראת", "מלכי", "עכו\"ם", "שאם", "יזכה", "יבחין", "בין", "מלכי", "ישראל", "למלכי", "עכו\"ם", "אמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'"]
def paragraph7 : List String := ["כדרבא", "דאמר", "רבא", "דבר", "תורה", "אהל", "כל", "שיש", "בו", "חלל", "טפח", "חוצץ", "בפני", "הטומאה", "ושאין", "בו", "חלל", "טפח", "אינו", "חוצץ", "בפני", "הטומאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayLeap (israelKing gentileKing coffinHasSpace : Bool) : Bool := (israelKing || gentileKing) && coffinHasSpace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-tzadok-(i)» then decide ((words.drop 3).take 4 = ["אלעזר", "בר", "צדוק", "מדלגין"]) else
  if p = «rava» then decide ((words.drop 46).take 3 = ["דאמר", "רבא", "דבר"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rabbi-elazar-b-tzadok-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 10 = ["מדלגין", "היינו", "על", "גבי", "ארונות", "של", "מתים", "לקראת", "מלכי", "ישראל"]) ∧
    (mayLeap false true s = s ∧ mayLeap true g s = s) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (i g : Bool) :
    (inPassage «rabbi-elazar-b-tzadok-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 51).take 8 = ["כל", "שיש", "בו", "חלל", "טפח", "חוצץ", "בפני", "הטומאה"]) ∧
    (mayLeap i g false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.LeapingOverCoffinsForKings
