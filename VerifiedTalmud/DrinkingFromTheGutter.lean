import VerifiedTalmud.Catalog
/-! 99b:5. Below ten handbreadths. Anyhow. -/
namespace Talmud.DrinkingFromTheGutter
open Catalog

def words : List String := ["מתני׳", "קולט", "אדם", "מן", "המזחילה", "למטה", "מי'", "טפחים", "ומן", "הצינור", "מ\"מ", "שותה:"]

abbrev drinks3859 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["קולט", "אדם", "מן", "המזחילה", "למטה", "מי'", "טפחים"]) ∧
    (drinks3859 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ומן", "הצינור", "מ\"מ", "שותה:"]) ∧
    (drinks3859 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrinkingFromTheGutter
