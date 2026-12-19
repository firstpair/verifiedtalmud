import VerifiedTalmud.Catalog
/-! 30a:1. Two services. One or two. -/
namespace Talmud.OneOrTwoServices
open Catalog

def words : List String := ["אין", "רישא", "בשתי", "עבודות", "סיפא", "בין", "בעבודה", "אחת", "בין", "בשתי", "עבודות:"]

abbrev clauses3850 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["אין", "רישא", "בשתי", "עבודות"]) ∧
    (clauses3850 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["סיפא", "בין", "בעבודה", "אחת", "בין", "בשתי", "עבודות:"]) ∧
    (clauses3850 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOrTwoServices
