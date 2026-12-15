import VerifiedTalmud.Catalog
/-! 70b:1–2. Both kosher classes are subject to the category of tereifa. The first distinction alone cannot exclude the wild species. In this classification the dietary distinction narrows the scope of the ritual purity exemption. -/
namespace Talmud.TwoFiltersForTheFatExemption
open Catalog

def paragraph1 : List String := ["כשבא", "בדרך", "זו", "היא", "בטהורה", "כשבא", "בדרך", "זו", "היא", "בטמאה", "ת\"ל", "טריפה", "מי", "שיש", "במינה", "טריפה"]
def paragraph2 : List String := ["אוציא", "את", "הטמאה", "שאין", "במינה", "טריפה", "ולא", "אוציא", "את", "החיה", "שיש", "במינה", "טריפה", "ת\"ל", "(ויקרא", "ז,", "כד)", "ואכל", "לא", "תאכלוהו", "מי", "שחלבה", "אסור", "ובשרה", "מותר", "יצא", "חיה", "שחלבה", "ובשרה", "מותר"]

def words : List String := paragraph1 ++ paragraph2
inductive Species where | domesticKosher | wildKosher | nonkosher deriving DecidableEq
open Species
abbrev tereifaApplies (s : Species) := s ≠ nonkosher
abbrev prohibitedFat (s : Species) := s ≠ wildKosher

theorem textualCase  :
    ((words.drop 10).take 6 = ["ת\"ל", "טריפה", "מי", "שיש", "במינה", "טריפה"] ∧
     (words.drop 22).take 7 = ["ולא", "אוציא", "את", "החיה", "שיש", "במינה", "טריפה"]) ∧
    (tereifaApplies wildKosher ∧ tereifaApplies domesticKosher ∧ ¬ tereifaApplies nonkosher) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Species) :
    ((words.drop 36).take 5 = ["מי", "שחלבה", "אסור", "ובשרה", "מותר"] ∧
     (words.drop 41).take 5 = ["יצא", "חיה", "שחלבה", "ובשרה", "מותר"]) ∧
    ((tereifaApplies s ∧ prohibitedFat s) ↔ s = domesticKosher) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoFiltersForTheFatExemption
