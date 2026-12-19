import VerifiedTalmud.Catalog
/-! 48a:8. Neither. Supports. -/
namespace Talmud.DepositReturnedSupport
open Catalog

def words : List String := ["אי", "הכי", "תשומת", "יד", "נמי", "ליהדריה", "ולוקמיה", "כגון", "שנטלו", "הימנו", "וחזר", "והפקידו", "אצלו", "אי", "אהדריה", "קרא", "לא", "תיובתא", "ולא", "סייעתא", "השתא", "דלא", "אהדריה", "קרא", "מסייע", "ליה"]

abbrev supports4176 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 7 = ["אי", "אהדריה", "קרא", "לא", "תיובתא", "ולא", "סייעתא"]) ∧
    (supports4176 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["השתא", "דלא", "אהדריה", "קרא", "מסייע", "ליה"]) ∧
    (supports4176 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositReturnedSupport
