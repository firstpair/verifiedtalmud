import VerifiedTalmud.Catalog
/-! 46a:1. They recite the petition for forgiveness. The verse’s conclusion is outside their required recitation. When the rite is performed, forgiveness is assured. The flag tracks this specific assurance without addressing other grounds for forgiveness. -/
namespace Talmud.PriestlyPetitionAndTheAnswer
open Catalog

def words : List String := ["והכהנים", "אומרים", "(דברים", "כא,", "ח)", "כפר", "לעמך", "ישראל", "אשר", "פדית", "[ה']", "ואל", "תתן", "דם", "נקי", "בקרב", "עמך", "ישראל", "לא", "היו", "צריכין", "לומר", "ונכפר", "להם", "הדם", "אלא", "רוח", "הקודש", "מבשרתן", "אימתי", "שתעשו", "ככה", "הדם", "מתכפר", "להם"]

abbrev priestRecites (conclusion : Bool) := !conclusion
abbrev assurance (performed : Bool) := performed

theorem textualCase  :
    ((words.drop 0).take 2 = ["והכהנים", "אומרים"] ∧
     (words.drop 18).take 7 = ["לא", "היו", "צריכין", "לומר", "ונכפר", "להם", "הדם"]) ∧
    (priestRecites false = true ∧ priestRecites true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 10 = ["אלא", "רוח", "הקודש", "מבשרתן", "אימתי", "שתעשו", "ככה", "הדם", "מתכפר", "להם"]) ∧
    (assurance true = true ∧ priestRecites true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestlyPetitionAndTheAnswer
