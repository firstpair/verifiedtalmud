import VerifiedTalmud.Catalog
/-! 46a:8–9. The first flag marks his claim that the cloak seen was another and the second Rava’s view. The answer is valid and he need not produce the cloak; without that claim he must. -/
namespace Talmud.SwindlersOfPumbedita
open Catalog

def paragraph8 : List String := ["א\"ל", "אביי", "לרבא", "תא", "אחוי", "לך", "רמאי", "דפומבדיתא", "מאי", "עבדי", "אמר", "ליה", "הב", "לי", "סרבלאי", "לא", "היו", "דברים", "מעולם", "הא", "אית", "לי", "סהדי", "דחזיוה", "גבך", "אמר", "ליה", "ההוא", "אחרינא", "הוה", "אפקיניה", "ונחזינהו", "אמר", "ליה", "איברא", "לא", "מפיקנא", "ליה"]
def paragraph9 : List String := ["אמר", "רבא", "שפיר", "קאמר", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustProduce (claimsOther ravaView : Bool) := !(claimsOther && ravaView)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 5 = ["אמר", "ליה", "ההוא", "אחרינא", "הוה"]) ∧
    (mustProduce c r = false ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["אמר", "רבא", "שפיר", "קאמר", "ליה"]) ∧
    (mustProduce true true = false ∧ mustProduce false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SwindlersOfPumbedita
