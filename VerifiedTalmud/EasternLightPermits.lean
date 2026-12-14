import VerifiedTalmud.Catalog
/-! 5a:16–17. A true flag marks a passage in which the term of being is written. He explains the view by the rule that the lightening of the eastern sky permits, a rule also given in Rabbi Yoḥanan’s name. -/
namespace Talmud.EasternLightPermits
open Catalog

def paragraph16 : List String := ["אמאי", "קא", "מותיב", "רב", "פפא", "והא", "רב", "פפא", "הוא", "דאמר", "שאני", "הלכות", "מצורע", "דכתיבא", "בהו", "הוייה", "אלא", "רב", "פפא", "הכי", "קא", "קשיא", "ליה", "אימא", "ה\"מ", "עבודה", "שחיטה", "לאו", "עבודה", "היא", "ואי", "אין", "מחוסר", "זמן", "לבו", "ביום", "יהא", "אחר", "ממרס", "בדמה", "ולקריב", "אשם", "והדר", "ליקרב", "חטאת"]
def paragraph17 : List String := ["אלא", "אמר", "רב", "פפא", "היינו", "טעמא", "דר\"ל", "דקסבר", "האיר", "מזרח", "מתיר", "דרבי", "יוחנן", "ור\"ל", "דאמרי", "תרוייהו", "אפילו", "בזמן", "שבית", "המקדש", "קיים"]

def words : List String := paragraph16 ++ paragraph17
abbrev indispensable (written : Bool) := written
abbrev explains (p : Person) : Bool := decide (p = «rav-pappa»)
abbrev newGrainPermitted (dawned : Bool) := dawned

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 1 = ["פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["שאני", "הלכות", "מצורע", "דכתיבא", "בהו", "הוייה"]) ∧
    (indispensable w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 3 = ["האיר", "מזרח", "מתיר"]) ∧
    (explains «rav-pappa» = true ∧ newGrainPermitted true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EasternLightPermits
