import VerifiedTalmud.Catalog
/-! 25a:1. Only once he covers his heart; flags: it is prayer, the heart is covered. The word “but” sets prayer apart: for the Shema the cover is not required. -/
namespace Talmud.CoverTheHeartForPrayer
open Catalog

def words : List String := ["אבל", "לתפלה", "עד", "שיכסה", "את", "לבו"]

abbrev mayRecite (isPrayer heartCovered : Bool) : Bool := !isPrayer || heartCovered

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["אבל", "לתפלה", "עד", "שיכסה", "את", "לבו"]) ∧
    (mayRecite true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עד", "שיכסה"]) ∧
    (mayRecite false false = true ∧ mayRecite true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoverTheHeartForPrayer
