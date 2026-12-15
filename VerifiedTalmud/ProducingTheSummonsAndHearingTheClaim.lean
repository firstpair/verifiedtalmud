import VerifiedTalmud.Catalog
/-! 70b:2. Separate the initial mention of the summons from its physical display. The question about sending intervenes. The man and the document are pointed out together. The final invitation addresses the appearance of favoritism. -/
namespace Talmud.ProducingTheSummonsAndHearingTheClaim
open Catalog

def words : List String := ["א\"ל", "מאי", "שיאטיה", "דמר", "הכא", "אמר", "ליה", "טסקא", "דהזמנותא", "שדר", "מר", "אבתראי", "אמר", "ליה", "השתא", "שותא", "דמר", "לא", "גמירנא", "טסקא", "דהזמנותא", "משדרנא", "למר", "אפיק", "דיסקא", "דהזמנותא", "מבי", "חדיה", "ואחזי", "ליה", "אמר", "ליה", "הא", "גברא", "והא", "דסקא", "אמר", "ליה", "הואיל", "ואתא", "מר", "להכא", "לישתעי", "מיליה", "כי", "היכי", "דלא", "לימרו", "מחנפי", "רבנן", "אהדדי"]

inductive Step where | inquiry | summons | doubt | display | hearing deriving DecidableEq
abbrev dialogue := [Step.inquiry,.summons,.doubt,.display,.hearing]
abbrev evidence := (words.drop 32).take 4

theorem textualCase  :
    ((words.drop 7).take 5 = ["טסקא", "דהזמנותא", "שדר", "מר", "אבתראי"] ∧
     (words.drop 21).take 2 = ["משדרנא", "למר"] ∧
     (words.drop 23).take 3 = ["אפיק", "דיסקא", "דהזמנותא"]) ∧
    (dialogue.idxOf .summons < dialogue.idxOf .doubt ∧ dialogue.idxOf .doubt < dialogue.idxOf .display) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["הא", "גברא", "והא", "דסקא"] ∧
     (words.drop 42).take 9 = ["לישתעי", "מיליה", "כי", "היכי", "דלא", "לימרו", "מחנפי", "רבנן", "אהדדי"]) ∧
    (evidence = ["הא","גברא","והא","דסקא"] ∧ dialogue.drop 3 = [.display,.hearing]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProducingTheSummonsAndHearingTheClaim
