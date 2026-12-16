import VerifiedTalmud.Catalog
/-! 8b:9. The opening plural verbs in the invitation of Esau to Jacob are applied to the initial Roman alliance. The reply places my lord before his servant. The passage applies these contrasting roles to the subsequent Roman ascendancy. -/
namespace Talmud.TwoReadingsOfTheJourneyInGenesis
open Catalog

def words : List String := ["מעיקרא", "מאי", "דרוש", "ולבסוף", "מאי", "דרוש", "מעיקרא", "דרוש", "(בראשית", "לג,", "יב)", "נסעה", "ונלכה", "ואלכה", "לנגדך", "ולבסוף", "דרוש", "(בראשית", "לג,", "יד)", "יעבר", "נא", "אדני", "לפני", "עבדו"]

abbrev first458 := (words.drop 11).take 4
abbrev later458 := words.drop 20

theorem textualCase  :
    ((words.drop 11).take 4 = ["נסעה", "ונלכה", "ואלכה", "לנגדך"]) ∧
    (first458.take 2 = ["נסעה","ונלכה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["יעבר", "נא", "אדני", "לפני", "עבדו"]) ∧
    (later458.drop 2 = ["אדני","לפני","עבדו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheJourneyInGenesis
