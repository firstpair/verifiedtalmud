import VerifiedTalmud.Catalog
/-! 42a:16. It lists separate occasions at the border and on the battlefield. The inquiry returns to the first occasion in the list. -/
namespace Talmud.TwoOccasionsForThePriestlyAddress
open Catalog

def words : List String := ["אל", "ירך", "לבבכם", "אל", "תיראו", "כו'", "תנו", "רבנן", "פעמיים", "מדבר", "עמם", "אחת", "בספר", "ואחת", "במלחמה", "בספר", "מה", "הוא", "אומר"]

abbrev occasions364 := ["border","battlefield"]

theorem textualCase  :
    ((words.drop 8).take 7 = ["פעמיים", "מדבר", "עמם", "אחת", "בספר", "ואחת", "במלחמה"]) ∧
    (occasions364.length = 2 ∧ occasions364[0]? ≠ occasions364[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["בספר", "מה", "הוא", "אומר"]) ∧
    (occasions364[0]? = some "border") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOccasionsForThePriestlyAddress
