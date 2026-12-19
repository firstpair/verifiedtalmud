import VerifiedTalmud.Catalog
/-! 32a:13–14. Owner’s intent. The flag says whether before; a nazirite. -/
namespace Talmud.StolenAnimalNazirite
open Catalog

def paragraph13 : List String := ["ולא", "היא", "דהקדש", "בדעתא", "דמריה", "תלי:"]
def paragraph14 : List String := ["מתני׳", "מי", "שנדר", "בנזיר", "והלך", "להביא", "את", "בהמתו", "ומצאה", "שנגנבה", "אם", "עד", "שלא", "נגנבה", "בהמתו", "נזר", "הרי", "זה", "נזיר"]

def words : List String := paragraph13 ++ paragraph14
abbrev nazir4119 (beforeTheft : Bool) : Bool := beforeTheft

theorem textualCase  :
    ((words.drop 2).take 4 = ["דהקדש", "בדעתא", "דמריה", "תלי:"]) ∧
    (nazir4119 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["אם", "עד", "שלא", "נגנבה", "בהמתו", "נזר", "הרי", "זה", "נזיר"]) ∧
    (nazir4119 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenAnimalNazirite
