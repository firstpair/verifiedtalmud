import VerifiedTalmud.Catalog
/-! 90b:14. Consider a strictly more frequent first offering against a potentially holier second one. With holiness tied both rules use frequency. Without a frequency advantage this model awards no preference to the first. Apply the reply that the same Sabbath can elevate both offerings. With that ground shared, the two criteria give identical answers concerning the more frequent offering. -/
namespace Talmud.FrequencyOrSanctity
open Catalog

def words : List String := ["גמ׳", "איבעיא", "להו", "תדיר", "ומקודש", "איזה", "מהם", "קודם", "תדיר", "קודם", "משום", "דתדיר", "או", "דלמא", "מקודש", "קדים", "דקדיש", "תא", "שמע", "תמידין", "קודמין", "למוספין"]
def context91ap1 : List String := ["ואף", "ע\"ג", "דמוספין", "קדישי", "אטו", "שבת", "למוספין", "אהנאי", "לתמידין", "לא", "אהנאי"]


def frequencyFirst (often _holier : Bool) := often
def sanctityFirst (often otherHolier : Bool) := often && !otherHolier

theorem contestedCase (f h : Bool) :
    ((words.drop 3).take 5 = ["תדיר", "ומקודש", "איזה", "מהם", "קודם"]) ∧
    (frequencyFirst f h ≠ sanctityFirst f h ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem sabbathIncludesBoth (f : Bool) :
    ((context91ap1.drop 4).take 7 = ["אטו", "שבת", "למוספין", "אהנאי", "לתמידין", "לא", "אהנאי"] ∧
     (words.drop 17).take 5 = ["תא", "שמע", "תמידין", "קודמין", "למוספין"]) ∧
    (frequencyFirst f false = sanctityFirst f false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FrequencyOrSanctity
