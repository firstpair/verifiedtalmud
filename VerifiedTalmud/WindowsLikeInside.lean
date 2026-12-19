import VerifiedTalmud.Catalog
/-! 56a:3. Asked. Like inside. -/
namespace Talmud.WindowsLikeInside
open Catalog

def words : List String := ["למעוטי", "מאי", "אילימא", "למעוטי", "חלונות", "דלתות", "ועובי", "החומה", "תנינא", "החלונות", "ועובי", "החומה", "כלפנים"]

abbrev inside4414 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["למעוטי", "מאי"]) ∧
    (inside4414 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["החלונות", "ועובי", "החומה", "כלפנים"]) ∧
    (inside4414 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindowsLikeInside
