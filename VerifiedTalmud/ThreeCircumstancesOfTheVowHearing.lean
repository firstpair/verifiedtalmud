import VerifiedTalmud.Catalog
/-! 77b:1. Follow the aligned reading of the opening phrase as a location. Keep the three circumstances of the reported hearing together. Check for standing, acting alone, and nighttime in a single occurrence. This account alone does not establish a general permission. -/
namespace Talmud.ThreeCircumstancesOfTheVowHearing
open Catalog

def words : List String := ["בקיטונא", "דבי", "רב", "עומד", "יחידי", "ובלילה"]

abbrev setting := words.take 3
abbrev circumstances := words.drop 3

theorem textualCase  :
    ((words.drop 0).take 3 = ["בקיטונא", "דבי", "רב"] ∧
     (words.drop 3).take 3 = ["עומד", "יחידי", "ובלילה"]) ∧
    (setting = ["בקיטונא","דבי","רב"] ∧ circumstances = ["עומד","יחידי","ובלילה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["עומד", "יחידי", "ובלילה"]) ∧
    ("עומד" ∈ circumstances ∧ "יחידי" ∈ circumstances ∧ "ובלילה" ∈ circumstances) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeCircumstancesOfTheVowHearing
