import VerifiedTalmud.Catalog
/-! 8a:23. She is not betrothed: the pledge is not the money. The flags mark that he gave the money and that he gave a pledge instead. Rava reports it in the name of Rav Naḥman (bar Yaakov). -/
namespace Talmud.CollateralInsteadOfTheManeh
open Catalog

def words : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "אמר", "לה", "התקדשי", "לי", "במנה", "והניח", "לה", "משכון", "עליה", "אינה", "מקודשת"]

abbrev betrothed (gaveMoney gaveCollateral : Bool) : Bool := gaveMoney && !gaveCollateral
abbrev reporter : Person := «rava»
abbrev authority : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 6 = ["והניח", "לה", "משכון", "עליה", "אינה", "מקודשת"]) ∧
    (betrothed false c = false ∧ betrothed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "אמר", "רב", "נחמן"]) ∧
    (reporter = «rava» ∧ authority = «rav-nachman-b-yaakov» ∧ betrothed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollateralInsteadOfTheManeh
