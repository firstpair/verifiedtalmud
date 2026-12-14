import VerifiedTalmud.Catalog
/-! 60a:27–30. Rabbi Abahu stood on a pillar and saved a hundred and one men with one arm; the definition counts hundreds and units. The first flag marks permission granted by the verse and the second a physician. Abaye says the verse gives the physician permission to heal, so one should not say that healing is not the way of people. -/
namespace Talmud.HealingForFree
open Catalog

def paragraph27 : List String := ["ר'", "אבהו", "על", "לבי", "בני", "אפחית", "בי", "בני", "מתותיה", "אתרחיש", "ליה", "ניסא", "קם", "על", "עמודא", "שזיב", "מאה", "וחד", "גברי", "בחד", "אבריה", "אמר", "היינו", "דר'", "אחא"]
def paragraph28 : List String := ["דאמר", "רב", "אחא", "הנכנס", "להקיז", "דם", "אומר", "יהי", "רצון", "מלפניך", "יי'", "אלהי", "שיהא", "עסק", "זה", "לי", "לרפואה", "ותרפאני", "כי", "אל", "רופא", "נאמן", "אתה", "ורפואתך", "אמת", "לפי", "שאין", "דרכן", "של", "בני", "אדם", "לרפאות", "אלא", "שנהגו"]
def paragraph29 : List String := ["אמר", "אביי", "לא", "לימא", "אינש", "הכי", "דתני", "דבי", "רבי", "ישמעאל", "(שמות", "כא,", "יט)", "ורפא", "ירפא", "מכאן", "שניתנה", "רשות", "לרופא", "לרפאות"]
def paragraph30 : List String := ["כי", "קאי", "מאי", "אומר", "אמר", "רב", "אחא", "ברוך", "רופא", "חנם"]

def words : List String := paragraph27 ++ paragraph28 ++ paragraph29 ++ paragraph30
abbrev saved (hundreds ones : Nat) : Nat := 100 * hundreds + ones
abbrev physicianMay (permission physician : Bool) := permission && physician

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rav-aha» then decide ((words.drop 25).take 3 = ["דאמר", "רב", "אחא"]) else
  if p = «abaye» then decide ((words.drop 59).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 4 = ["שזיב", "מאה", "וחד", "גברי"]) ∧
    (saved 1 1 = 101 ∧ saved 0 n = n) := by
  refine ⟨by decide, ?_⟩
  unfold saved
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 74).take 5 = ["מכאן", "שניתנה", "רשות", "לרופא", "לרפאות"]) ∧
    (physicianMay true p = p ∧ physicianMay false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HealingForFree
