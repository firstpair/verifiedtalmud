import VerifiedTalmud.Catalog
/-! 15b:9–10. Represent redemption by a relative and by another person as the two cases. An unrestricted reading gives release in either case. Model two rival rules each choosing exactly one class. The passage shifts the choice between them to reasoning. -/
namespace Talmud.ReadingRedemptionInBothDirections
open Catalog

def paragraph9 : List String := ["אי", "הכי", "באלה", "למה", "לי", "אי", "לאו", "באלה", "ה\"א", "מקרא", "נדרש", "בין", "לפניו", "בין", "לאחריו", "והכל", "לשחרור"]
def paragraph10 : List String := ["אי", "הכי", "הדר", "קושיא", "לדוכתיה", "אלא", "בסברא", "קמיפלגי"]

def words : List String := paragraph9 ++ paragraph10
abbrev releases (both relativesFirst relative : Bool) := both || (relative == relativesFirst)

theorem textualCase (p : Bool) :
    ((words.drop 5).take 3 = ["אי", "לאו", "באלה"] ∧
     (words.drop 9).take 8 = ["מקרא", "נדרש", "בין", "לפניו", "בין", "לאחריו", "והכל", "לשחרור"]) ∧
    (releases true p true = true ∧ releases true p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    ((words.drop 19).take 6 = ["הדר", "קושיא", "לדוכתיה", "אלא", "בסברא", "קמיפלגי"]) ∧
    (releases false true r ≠ releases false false r ∧ releases false r r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReadingRedemptionInBothDirections
