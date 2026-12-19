import VerifiedTalmud.Catalog
/-! 10b:28. Tannaim. Bring witness. -/
namespace Talmud.CarcassDepreciationTannaim
open Catalog

def words : List String := ["לימא", "פחת", "נבילה", "תנאי", "היא", "דתניא", "אם", "טרף", "יטרף", "יביאהו", "עד"]

abbrev disputed4920 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["לימא", "פחת", "נבילה", "תנאי", "היא"]) ∧
    (disputed4920 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["אם", "טרף", "יטרף", "יביאהו", "עד"]) ∧
    (disputed4920 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassDepreciationTannaim
