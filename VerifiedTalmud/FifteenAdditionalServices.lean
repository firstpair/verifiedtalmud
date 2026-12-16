import VerifiedTalmud.Catalog
/-! 132b:16. The starting point is conveyance of the blood alone in the rule about priestly gifts. The question adds fifteen distinct services. The examples continue on 133a. -/
namespace Talmud.FifteenAdditionalServices
open Catalog

def words : List String := ["אין", "לי", "אלא", "זה", "בלבד", "מנין", "לרבות", "חמש", "עשרה", "עבודות", "כגון", "היציקות", "והבלילות", "והפתיתות", "והמליחות", "תנופות", "והגשות", "[והקמיצות]", "הקטרות", "(והמציות)", "[והמליקות]"]

abbrev scope600 (extra : Nat) := 1 + extra

theorem textualCase  :
    ((words.drop 0).take 5 = ["אין", "לי", "אלא", "זה", "בלבד"]) ∧
    (scope600 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 5).take 5 = ["מנין", "לרבות", "חמש", "עשרה", "עבודות"]) ∧
    (scope600 n = 16 ↔ n = 15) := by
  refine ⟨by decide, ?_⟩
  unfold scope600
  omega

end Talmud.FifteenAdditionalServices
