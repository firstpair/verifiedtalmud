import VerifiedTalmud.Catalog
/-! 78a:1. The modifier suffices even with neither ten handbreadths of height nor the stated area. With a separate designation the area and height flags cannot change this result. Only named boards are tested. -/
namespace Talmud.TheBoardWithItsOwnName
open Catalog

def words : List String := ["שם", "לווי", "אבל", "אית", "ליה", "שם", "לווי", "אע\"ג", "דלא", "גבוה", "עשרה", "ואע\"ג", "דלא", "הוי", "ארבע", "אמות:"]

abbrev distinctBoard (named tall broad : Bool) := named || tall || broad

theorem textualCase  :
    ((words.drop 2).take 5 = ["אבל", "אית", "ליה", "שם", "לווי"] ∧
     (words.drop 7).take 4 = ["אע\"ג", "דלא", "גבוה", "עשרה"]) ∧
    (distinctBoard true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t b : Bool) :
    ((words.drop 11).take 5 = ["ואע\"ג", "דלא", "הוי", "ארבע", "אמות:"]) ∧
    (distinctBoard true t b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.TheBoardWithItsOwnName
