import VerifiedTalmud.Catalog
/-! 34b:5. The foods are non-sacred. False for the standard means preparation under teruma purity, true under sacrificial purity. The broader report includes both standards. The reply leaves the disagreement with the transmitters. -/
namespace Talmud.TwoTransmissionsOfTheTerumaLimitation
open Catalog

def words : List String := ["והא", "אף", "אני", "לא", "אמרתי", "אלא", "בתרומה", "קאמר", "אמוראי", "נינהו", "ואליבא", "דרבי", "יוחנן"]

abbrev reaches (broad sacrificialStandard : Bool) := broad || !sacrificialStandard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 6 = ["אף", "אני", "לא", "אמרתי", "אלא", "בתרומה"]) ∧
    (reaches false false = true ∧ reaches false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["אמוראי", "נינהו", "ואליבא", "דרבי", "יוחנן"]) ∧
    (reaches true s ≠ reaches false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoTransmissionsOfTheTerumaLimitation
