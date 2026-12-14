import VerifiedTalmud.Catalog
/-! 18b:15–17. The number is the day of Tishrei and the flag that Megillat Ta’anit is in force. The third of Tishrei, when mention of the Name in documents was abolished, is a day on which fasting is forbidden. The documents had been dated “to Yoḥanan, High Priest of God Most High”. The list speaks of the time the Temple stood, when Megillat Ta’anit was in force; afterwards the day carries no prohibition. -/
namespace Talmud.NameOfHeavenInDocuments
open Catalog

def paragraph15 : List String := ["מותיב", "רב", "אחא", "בר", "הונא", "בתלתא", "בתשרי", "בטילת", "אדכרתא", "מן", "שטרייא", "שגזרה", "מלכות", "יון", "גזרה", "שלא", "להזכיר", "שם", "שמים", "על", "פיהם", "וכשגברה", "מלכות", "חשמונאי", "ונצחום", "התקינו", "שיהו", "מזכירין", "שם", "שמים", "אפילו", "בשטרות", "וכך", "היו", "כותבים", "בשנת", "כך", "וכך", "ליוחנן", "כהן", "גדול", "לאל", "עליון"]
def paragraph16 : List String := ["וכששמעו", "חכמים", "בדבר", "אמרו", "למחר", "זה", "פורע", "את", "חובו", "ונמצא", "שטר", "מוטל", "באשפה", "וביטלום", "ואותו", "היום", "עשאוהו", "יו\"ט", "ואי", "סלקא", "דעתך", "בטלה", "מגילת", "תענית", "קמייתא", "בטול", "אחרנייתא", "מוסיפין"]
def paragraph17 : List String := ["הכא", "במאי", "עסקינן", "בזמן", "שבית", "המקדש", "קיים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev fastForbidden (dayOfTishrei : Nat) (megillatTaanitInForce : Bool) : Bool := megillatTaanitInForce && dayOfTishrei == 3

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "הונא"]) else
  if p = «yochanan-the-high-priest» then decide ((words.drop 38).take 3 = ["ליוחנן", "כהן", "גדול"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 5).take 6 = ["בתלתא", "בתשרי", "בטילת", "אדכרתא", "מן", "שטרייא"]) ∧
    (fastForbidden 3 true = true ∧ fastForbidden 4 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 74).take 4 = ["בזמן", "שבית", "המקדש", "קיים"]) ∧
    (fastForbidden 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NameOfHeavenInDocuments
