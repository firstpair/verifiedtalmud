import VerifiedTalmud.Catalog
/-! 50b:19. Inside. Override. -/
namespace Talmud.HighPriestGriddleOverridesSabbath
open Catalog

def words : List String := ["תנן", "התם", "חביתי", "כ\"ג", "לישתן", "ועריכתן", "ואפייתן", "בפנים", "ודוחות", "את", "השבת"]

abbrev overrides4670 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["חביתי", "כ\"ג", "לישתן", "ועריכתן", "ואפייתן", "בפנים"]) ∧
    (overrides4670 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["ודוחות", "את", "השבת"]) ∧
    (overrides4670 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestGriddleOverridesSabbath
