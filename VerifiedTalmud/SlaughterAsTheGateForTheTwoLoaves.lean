import VerifiedTalmud.Catalog
/-! 47a:1. The opening clause gives a necessary condition for the Shavuot sheep to consecrate their accompanying bread. Both outcomes remain logically consistent with necessity alone. The following discussion supplies qualifications concerning intention. -/
namespace Talmud.SlaughterAsTheGateForTheTwoLoaves
open Catalog

def words : List String := ["ת\"ר", "כבשי", "עצרת", "אין", "מקדשין", "את", "הלחם", "אלא", "בשחיטה"]

abbrev compatible717 (slaughter consecrated : Bool) := consecrated = true → slaughter = true

theorem textualCase (c : Bool) :
    ((words.drop 1).take 8 = ["כבשי", "עצרת", "אין", "מקדשין", "את", "הלחם", "אלא", "בשחיטה"]) ∧
    (compatible717 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 3).take 6 = ["אין", "מקדשין", "את", "הלחם", "אלא", "בשחיטה"]) ∧
    (compatible717 true true ∧ compatible717 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterAsTheGateForTheTwoLoaves
