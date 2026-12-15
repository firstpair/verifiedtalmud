import VerifiedTalmud.Catalog
/-! 47b:4. Track only loss of remainder between taking and burning the handful. True as first argument means uncertain flour is burned first. Require preservation of the remainder in both possible readings of the flour between the fingers. -/
namespace Talmud.HandfulBeforeUncertainFlour
open Catalog

def words : List String := ["היכי", "עביד", "אמר", "רבי", "חנינא", "מקטיר", "קומץ", "לחודיה", "תחלה", "והדר", "בין", "הבינים", "דאי", "אמרת", "בין", "הבינים", "ברישא", "דילמא", "שירים", "נינהו", "והוו", "להו", "שירים", "שחסרו", "בין", "קמיצה", "[להקטרה]", "ואמר", "מר", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "אין", "מקטירין", "עליהן", "את", "הקומץ"]

abbrev deficient (uncertainFirst isRemainder : Bool) := uncertainFirst && isRemainder
abbrev safeOrder (first : Bool) := ¬ deficient first true ∧ ¬ deficient first false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 10 = ["אמר", "רבי", "חנינא", "מקטיר", "קומץ", "לחודיה", "תחלה", "והדר", "בין", "הבינים"] ∧
     (words.drop 12).take 8 = ["דאי", "אמרת", "בין", "הבינים", "ברישא", "דילמא", "שירים", "נינהו"]) ∧
    (deficient true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 29).take 10 = ["שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "אין", "מקטירין", "עליהן", "את", "הקומץ"]) ∧
    (safeOrder f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HandfulBeforeUncertainFlour
