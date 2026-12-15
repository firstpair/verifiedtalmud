import VerifiedTalmud.Catalog
/-! 140b:9. The flag says the estate is small. In a small estate the daughters push the tumtum to the sons’ side, so he inherits like a son. First flag: the estate is small; second: the tumtum claims sustenance with the daughters. In a large estate the sons push him to the daughters, who are sustained. -/
namespace Talmud.TumtumInheritsAsASon
open Catalog

def words : List String := ["מיתיבי", "טומטום", "יורש", "כבן", "וניזון", "כבת", "בשלמא", "לרבא", "יורש", "כבן", "בנכסים", "מועטין", "וניזון", "כבת", "בנכסים", "מרובין"]

abbrev inheritsAsSon (smallEstate : Bool) : Bool := smallEstate
abbrev sustainedAsDaughter (smallEstate claimsDaughter : Bool) : Bool := !smallEstate && claimsDaughter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["לרבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["יורש", "כבן", "בנכסים", "מועטין"]) ∧
    (inheritsAsSon true = true ∧ inheritsAsSon false = false ∧ sustainedAsDaughter true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["וניזון", "כבת", "בנכסים", "מרובין"]) ∧
    (sustainedAsDaughter false true = true ∧ sustainedAsDaughter false false = false ∧ sustainedAsDaughter true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TumtumInheritsAsASon
