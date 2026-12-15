import VerifiedTalmud.Catalog
/-! 30a:2. The flags mark that he reached the far bank and that he crossed. Arrival needs both; the ferry prevented the crossing. The flags mark that the husband arrived within the thirty days and that he made the condition. The divorce takes effect when the condition was made and he did not arrive; Shmuel says calling out from the other bank is not arriving. -/
namespace Talmud.StoppedByTheFerryWithinThirtyDays
open Catalog

def words : List String := ["ההוא", "דאמר", "אי", "לא", "אתינא", "עד", "תלתין", "יומין", "ליהוי", "גיטא", "אתא", "ופסקיה", "מברא", "אמר", "להו", "חזו", "דאתאי", "חזו", "דאתאי", "אמר", "שמואל", "לא", "שמיה", "מתיא"]

abbrev countsAsArrived (reachedBank crossed : Bool) : Bool := reachedBank && crossed
abbrev divorceTakesEffect (arrivedInTime conditionMade : Bool) : Bool := conditionMade && !arrivedInTime

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["אתא", "ופסקיה", "מברא"]) ∧
    (countsAsArrived r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (a c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 3 = ["לא", "שמיה", "מתיא"]) ∧
    (divorceTakesEffect a c = true ↔ a = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.StoppedByTheFerryWithinThirtyDays
