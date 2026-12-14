import VerifiedTalmud.Catalog
/-! 33b:11. The first flag records a portico that is like a proper room; the second a Roman portico. It is like a proper hall. -/
namespace Talmud.MezuzaForAGatehouseAndPortico
open Catalog

def words : List String := ["מיתיבי", "בית", "שער", "אכסדרה", "ומרפסת", "חייבין", "במזוזה", "באכסדרה", "דבי", "רב", "אכסדרה", "דבי", "רב", "כאינדרונא", "מעלייתא", "הוא", "באכסדרה", "רומיתא"]

abbrev obligated (likeRoom roman : Bool) := likeRoom || roman

theorem textualCase (r : Bool) :
    ((words.drop 1).take 6 = ["בית", "שער", "אכסדרה", "ומרפסת", "חייבין", "במזוזה"]) ∧
    (obligated r true = true ∧ obligated false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 10).take 6 = ["אכסדרה", "דבי", "רב", "כאינדרונא", "מעלייתא", "הוא"]) ∧
    (obligated true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MezuzaForAGatehouseAndPortico
