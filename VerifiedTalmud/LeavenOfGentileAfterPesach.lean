import VerifiedTalmud.Catalog
/-! 29a:5–6. The flag marks leaven that belonged to a gentile. The Gemara tests the teaching against Rava and Rav Aḥa bar Yaakov. The flags mark leaven of others and leaven of the Temple treasury. -/
namespace Talmud.LeavenOfGentileAfterPesach
open Catalog

def paragraph5 : List String := ["בשלמא", "לרבא", "היינו", "דקתני", "של", "ישראל", "אסור", "משום", "שנאמר", "לא", "יראה", "אלא", "לרב", "אחא", "בר", "יעקב", "משום", "לא", "יאכל", "חמץ", "מיבעי", "ליה"]
def paragraph6 : List String := ["מי", "סברת", "אסיפא", "קאי", "ארישא", "קאי", "והכי", "קאמר", "חמץ", "של", "נכרי", "שעבר", "עליו", "הפסח", "מותר", "בהנאה", "משום", "שנאמר", "לא", "יראה", "לך", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "ויליף", "שאור", "דאכילה", "משאור", "דראייה"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted (gentile : Bool) := gentile

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 13).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["של", "ישראל", "אסור", "משום", "שנאמר", "לא", "יראה"]) ∧
    (permitted g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 43).take 11 = ["שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה"]) ∧
    ((o || h) = true ↔ o = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

end Talmud.LeavenOfGentileAfterPesach
