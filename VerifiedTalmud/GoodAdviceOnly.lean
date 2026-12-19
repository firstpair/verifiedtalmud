import VerifiedTalmud.Catalog
/-! 39a:7. There. Advice. -/
namespace Talmud.GoodAdviceOnly
open Catalog

def words : List String := ["ורבנן", "דילמא", "התם", "עצה", "טובה", "קמ\"ל:"]

abbrev advice5668 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ורבנן", "דילמא", "התם"]) ∧
    (advice5668 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["עצה", "טובה", "קמ\"ל:"]) ∧
    (advice5668 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoodAdviceOnly
