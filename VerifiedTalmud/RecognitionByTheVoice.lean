import VerifiedTalmud.Catalog
/-! 96a:1–2. The flag says whether recognition is visual or otherwise sensory. A blind man knows his wife by her voice. -/
namespace Talmud.RecognitionByTheVoice
open Catalog

def paragraph1 : List String := ["ולא", "מהדרינן", "בטביעות", "עינא", "השתא", "דשמעתינהו", "להני", "שמעתתא", "אמינא", "טביעות", "עינא", "עדיפא"]
def paragraph2 : List String := ["דאי", "לא", "תימא", "הכי", "היאך", "סומא", "מותר", "באשתו", "ובני", "אדם", "איך", "מותרין", "בנשותיהן", "בלילה", "אלא", "בטביעות", "עינא", "דקלא", "הכא", "נמי", "בטביעות", "עינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev reliable2666 (visual : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 4).take 8 = ["השתא", "דשמעתינהו", "להני", "שמעתתא", "אמינא", "טביעות", "עינא", "עדיפא"]) ∧
    (reliable2666 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["היאך", "סומא", "מותר", "באשתו"]) ∧
    (reliable2666 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecognitionByTheVoice
