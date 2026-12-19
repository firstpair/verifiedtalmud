import VerifiedTalmud.Catalog
/-! 61a:17–18. To prevent it. Even in public. -/
namespace Talmud.ToPreventEpilepsy
open Catalog

def paragraph17 : List String := ["לא", "שנכפה", "אלא", "שלא", "יכפה"]
def paragraph18 : List String := ["וקושר", "ומתיר", "אפילו", "ברה\"ר", "ובלבד", "שלא", "יקשרנו"]

def words : List String := paragraph17 ++ paragraph18
abbrev preventive3834 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["לא", "שנכפה", "אלא", "שלא", "יכפה"]) ∧
    (preventive3834 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["וקושר", "ומתיר", "אפילו", "ברה\"ר"]) ∧
    (preventive3834 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToPreventEpilepsy
