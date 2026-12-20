import VerifiedTalmud.Catalog
import VerifiedTalmud.FrequencyOrSanctity
/-! 91a:3. Take the New Moon offering as more frequent. Model an advantage from the day as exclusive only when it benefits the other offering alone. When either both offerings or neither gains this additional sanctity, no contrast between the preference rules follows from this particular consideration. -/
namespace Talmud.ACommonDayForTwoAdditions
open Catalog

def words : List String := ["תא", "שמע", "מוספי", "ראש", "חודש", "קודמין", "למוספי", "ראש", "השנה", "אע\"ג", "דראש", "השנה", "קדשה", "אטו", "ראש", "השנה", "למוספי", "דידיה", "אהני", "למוספי", "ראש", "חודש", "לא", "אהני"]
def context91ap2 : List String := ["ת\"ש", "מוספי", "שבת", "קודמין", "למוספי", "ראש", "חודש", "אטו", "ראש", "חודש", "למוספין", "דידיה", "אהני", "למוספי", "שבת", "לא", "אהני"]


open FrequencyOrSanctity
def exclusive (first second : Bool) := second && !first

theorem sharedSanctity (f s : Bool) :
    ((context91ap2.drop 1).take 6 = ["מוספי", "שבת", "קודמין", "למוספי", "ראש", "חודש"] ∧
     (words.drop 2).take 7 = ["מוספי", "ראש", "חודש", "קודמין", "למוספי", "ראש", "השנה"] ∧
     (words.drop 19).take 5 = ["למוספי", "ראש", "חודש", "לא", "אהני"]) ∧
    (frequencyFirst true (exclusive f s) ≠ sanctityFirst true (exclusive f s) ↔ f = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem noDecisiveComparison (f d : Bool) :
    ((words.drop 13).take 6 = ["אטו", "ראש", "השנה", "למוספי", "דידיה", "אהני"]) ∧
    (frequencyFirst f (exclusive d d) = sanctityFirst f (exclusive d d)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.ACommonDayForTwoAdditions
