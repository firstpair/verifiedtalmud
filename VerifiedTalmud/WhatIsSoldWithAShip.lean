import VerifiedTalmud.Catalog
/-! 73a:3–4. Four go with it in any case: mast, sail, anchors and steering gear. Three more, the slaves, the sacks and the cargo, go only when he said so. The mast, the sail and, as Rabbi Ḥiyya teaches, the anchors. -/
namespace Talmud.WhatIsSoldWithAShip
open Catalog

def paragraph3 : List String := ["מתני׳", "המוכר", "את", "הספינה", "מכר", "את", "התורן", "ואת", "הנס", "ואת", "העוגין", "ואת", "כל", "המנהיגין", "אותה", "אבל", "לא", "מכר", "לא", "את", "העבדים", "ולא", "את", "המרצופין", "ולא", "את", "האנתיקי", "ובזמן", "שאמר", "לו", "היא", "וכל", "מה", "שבתוכה", "הרי", "כולן", "מכורין:"]
def paragraph4 : List String := ["גמ׳", "תורן", "איסקריא", "וכן", "הוא", "אומר", "(יחזקאל", "כז,", "ה)", "ארז", "מלבנון", "לקחו", "לעשות", "תורן", "עליך:", "נס", "אדרא", "וכן", "הוא", "אומר", "(יחזקאל", "כז,", "ז)", "שש", "ברקמה", "ממצרים", "היה", "מפרשך", "להיות", "לך", "לנס:", "עוגין", "תני", "רבי", "חייא", "אלו", "עוגינין", "שלה", "וכן", "הוא", "אומר", "(רות", "א,", "יג)", "הלהן", "תשברנה", "עד", "אשר", "יגדלו", "הלהן", "תעגנה", "לבלתי", "היות", "לאיש:"]

def words : List String := paragraph3 ++ paragraph4
abbrev soldItems (gear extras : Nat) (saidAllInside : Bool) : Nat := if saidAllInside then gear + extras else gear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 69).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 11 = ["מכר", "את", "התורן", "ואת", "הנס", "ואת", "העוגין", "ואת", "כל", "המנהיגין", "אותה"]) ∧
    (soldItems 4 3 false = 4 ∧ soldItems 4 3 true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 69).take 6 = ["תני", "רבי", "חייא", "אלו", "עוגינין", "שלה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhatIsSoldWithAShip
