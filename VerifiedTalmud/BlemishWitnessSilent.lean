import VerifiedTalmud.Catalog
/-! 66b:7. Not believed. He is silent. -/
namespace Talmud.BlemishWitnessSilent
open Catalog

def words : List String := ["האי", "בעל", "מום", "שפסולו", "ביחיד", "היכי", "דמי", "אי", "דקא", "מכחיש", "ליה", "מי", "מהימן", "אלא", "דשתיק"]

abbrev silent4209 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 6 = ["אי", "דקא", "מכחיש", "ליה", "מי", "מהימן"]) ∧
    (silent4209 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 2 = ["אלא", "דשתיק"]) ∧
    (silent4209 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishWitnessSilent
