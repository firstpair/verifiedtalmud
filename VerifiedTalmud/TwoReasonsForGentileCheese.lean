import VerifiedTalmud.Catalog
/-! 35b:6. The first flag marks cheese curdled with gentile wine vinegar (Rav Ḥisda), the second with orla sap (Rav Naḥman bar Yitzḥak). Either reason forbids all benefit. The mishna permits benefit from gentile cheese. That fits only a cheese with neither ingredient, so both reasons conflict with the mishna. -/
namespace Talmud.TwoReasonsForGentileCheese
open Catalog

def words : List String := ["בין", "לרב", "חסדא", "בין", "לרב", "נחמן", "בר", "יצחק", "תתסר", "בהנאה", "קשיא"]

abbrev benefitForbidden (wineVinegar orlaSap : Bool) : Bool := wineVinegar || orlaSap
abbrev mishnaFits (wineVinegar orlaSap : Bool) : Bool := !benefitForbidden wineVinegar orlaSap

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["לרב", "חסדא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 4).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 8 = ["בין", "לרב", "חסדא", "בין", "לרב", "נחמן", "בר", "יצחק"]) ∧
    (benefitForbidden true false = true ∧ benefitForbidden false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 3 = ["תתסר", "בהנאה", "קשיא"]) ∧
    (mishnaFits v o = true ↔ (v = false ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases o <;> decide

end Talmud.TwoReasonsForGentileCheese
