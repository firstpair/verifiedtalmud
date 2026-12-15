import VerifiedTalmud.Catalog
/-! 8b:10. Model the hypothetical inference that directing the payment conveys an intended gift to a close recipient. Both accounts reject that inference for a stranger. The proposed exception would matter precisely for the family case. The teaching blocks inferring a prior acceptance merely from closeness. -/
namespace Talmud.TheMissingFamilyCaseInTheGiftInference
open Catalog

def words : List String := ["ואי", "אשמעינן", "פלוני", "הכא", "הוא", "דכי", "אמרה", "תנם", "לפלוני", "לא", "הוו", "קידושי", "דלא", "מקרבא", "דעתה", "לגביה", "למיתבה", "ליה", "במתנה", "אבל", "אבא", "ואביך", "דמקרבא", "דעתה", "לגבייהו", "אימא", "במתנה", "יהביתיה", "ניהלייהו", "צריכא"]

abbrev inferredGift (assumeCloseness relative : Bool) := assumeCloseness && relative

theorem textualCase (a : Bool) :
    ((words.drop 7).take 9 = ["תנם", "לפלוני", "לא", "הוו", "קידושי", "דלא", "מקרבא", "דעתה", "לגביה"]) ∧
    (inferredGift a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    ((words.drop 19).take 6 = ["אבל", "אבא", "ואביך", "דמקרבא", "דעתה", "לגבייהו"] ∧
     (words.drop 29).take 1 = ["צריכא"]) ∧
    (inferredGift true r ≠ inferredGift false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheMissingFamilyCaseInTheGiftInference
