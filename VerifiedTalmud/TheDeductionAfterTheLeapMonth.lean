import VerifiedTalmud.Catalog
/-! 11a:14. The discussion of Isaac’s birth begins at 11a:13. Use six months as the starting span and count the additional month once. Now use days. The total includes the leap month. Any positive deduction for Sarah’s days reduces a positive total below the full span. This models the question before Mar Zutra’s answer. -/
namespace Talmud.TheDeductionAfterTheLeapMonth
open Catalog

def words : List String := ["אכתי", "בשיתא", "ירחי", "מי", "קא", "ילדה", "תנא", "אותה", "שנה", "מעוברת", "היתה", "סוף", "סוף", "כי", "מדלי", "מר", "יומי", "טומאה", "בצרי", "להו"]

abbrev span1702 (six extra lost : Nat) := six + extra - lost
def inPassage (p : Person) : Bool := [«sarah»,«isaac»].contains p

theorem textualCase (e : Nat) :
    (inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 6).take 5 = ["תנא", "אותה", "שנה", "מעוברת", "היתה"]) ∧
    (span1702 6 e 0 = 7 ↔ e = 1) := by
  refine ⟨by decide, ?_⟩
  unfold span1702
  omega

theorem consequence (s e d : Nat) :
    (inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 13).take 7 = ["כי", "מדלי", "מר", "יומי", "טומאה", "בצרי", "להו"]) ∧
    (span1702 s e d < s + e ↔ 0 < s + e ∧ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold span1702
  omega

end Talmud.TheDeductionAfterTheLeapMonth
