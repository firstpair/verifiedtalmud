import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether usable. Not. -/
namespace Talmud.FitForUseAmemar
open Catalog

def words : List String := ["אמר", "אמימר", "והוא", "דחזיין", "לתשמישתא", "אבל", "לא", "חזיין", "לתשמישתא", "לא"]

abbrev fit5666 (usable : Bool) : Bool := usable

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     (words.drop 2).take 3 = ["והוא", "דחזיין", "לתשמישתא"]) ∧
    (fit5666 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amemar» = true ∧
     (words.drop 5).take 5 = ["אבל", "לא", "חזיין", "לתשמישתא", "לא"]) ∧
    (fit5666 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitForUseAmemar
