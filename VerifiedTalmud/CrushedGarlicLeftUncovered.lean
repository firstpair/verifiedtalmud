import VerifiedTalmud.Catalog
/-! 7b:6. The first flag says the garlic is crushed, the second that it was left uncovered. Crushed garlic left uncovered is dangerous, since a snake may have tasted it. The danger Rav names is exposure; covered garlic carries no danger, crushed or not. -/
namespace Talmud.CrushedGarlicLeftUncovered
open Catalog

def words : List String := ["ואמר", "רבי", "יוסי", "בן", "שאול", "אמר", "רב", "האי", "תומא", "שחיקא", "סכנתא", "לגלויא:"]

abbrev dangerous (crushed uncovered : Bool) : Bool := crushed && uncovered

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 1).take 6 = ["רבי", "יוסי", "בן", "שאול", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 4 = ["בן", "שאול", "אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["האי", "תומא", "שחיקא", "סכנתא"]) ∧
    (dangerous true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["ואמר", "רבי", "יוסי", "בן", "שאול", "אמר", "רב"]) ∧
    (dangerous c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CrushedGarlicLeftUncovered
