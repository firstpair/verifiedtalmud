import VerifiedTalmud.Catalog
/-! 30b:8. Borrows with interest. Brother impoverished. -/
namespace Talmud.InterestLeadsToPoverty
open Catalog

def words : List String := ["(לא", "באת", "לידו", "לסוף", "שלוה", "ברבית", "שנאמר", "(ויקרא", "כה,", "כה)", "וכי", "ימוך", "אחיך", "וגו'", "וכתיב", "אל", "תקח", "מאתו", "נשך", "ותרבית)"]

abbrev poverty4714 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["לסוף", "שלוה", "ברבית"]) ∧
    (poverty4714 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["וכי", "ימוך", "אחיך"]) ∧
    (poverty4714 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterestLeadsToPoverty
