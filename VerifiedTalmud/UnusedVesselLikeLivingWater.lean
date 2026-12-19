import VerifiedTalmud.Catalog
/-! 15b:5. Living water. Unused. -/
namespace Talmud.UnusedVesselLikeLivingWater
open Catalog

def words : List String := ["והתם", "מנלן", "דכתיב", "(ויקרא", "יד,", "ה)", "ושחט", "את", "הצפור", "האחת", "אל", "כלי", "חרש", "על", "מים", "חיים", "מה", "מים", "חיים", "שלא", "נעשתה", "בהן", "מלאכה", "אף", "כלי", "שלא", "נעשתה", "בו", "מלאכה"]

abbrev unused4069 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 10 = ["ושחט", "את", "הצפור", "האחת", "אל", "כלי", "חרש", "על", "מים", "חיים"]) ∧
    (unused4069 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אף", "כלי", "שלא", "נעשתה", "בו", "מלאכה"]) ∧
    (unused4069 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnusedVesselLikeLivingWater
