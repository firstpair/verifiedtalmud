import VerifiedTalmud.Catalog
/-! 73b:1. Lashed. Taught and omitted. -/
namespace Talmud.TaughtAndOmittedTeruma
open Catalog

def words : List String := ["ואוכלן", "בטומאת", "עצמן", "לוקה", "מה", "שאין", "כן", "בתרומה", "לא", "קתני", "אלמא", "תני", "ושייר:"]

abbrev omitted4240 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואוכלן", "בטומאת", "עצמן", "לוקה"]) ∧
    (omitted4240 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["אלמא", "תני", "ושייר:"]) ∧
    (omitted4240 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaughtAndOmittedTeruma
