import VerifiedTalmud.Catalog
/-! 23a:17. The flags record recognition by sight and by voice. Either suffices in this model. Rav Yosef’s two examples lack sight. Identification fails only when voice recognition is missing as well. -/
namespace Talmud.BlindVoiceRecognition
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "יוסף", "היאך", "סומא", "מותר", "באשתו", "היאך", "בני", "אדם", "מותרים", "בנשותיהם", "בלילה", "אלא", "בטביעות", "עינא", "דקלא", "הכא", "נמי", "בטביעות", "עינא", "דקלא"]

abbrev identifies (sight voice : Bool) := sight || voice

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 9 = ["אלא", "בטביעות", "עינא", "דקלא", "הכא", "נמי", "בטביעות", "עינא", "דקלא"]) ∧
    (identifies false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 4 = ["היאך", "סומא", "מותר", "באשתו"] ∧
     (words.drop 8).take 6 = ["היאך", "בני", "אדם", "מותרים", "בנשותיהם", "בלילה"]) ∧
    (identifies s v = false ↔ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.BlindVoiceRecognition
