import VerifiedTalmud.Catalog
/-! 25b:3–4. Treat two components of the incense service as one unit. The proposal assigns two distinct services separate lots. The rarity and reward explain why this case needed explicit mention. Both possible policies for other tasks fit the observed single lot. -/
namespace Talmud.TheCoalPanAndTheScopeOfTheLottery
open Catalog

def paragraph3 : List String := ["איכא", "דאמרי", "דוקא", "מחתה", "וקטרת", "דחדא", "עבודה", "היא", "אבל", "שאר", "עבודות", "בעי", "פייס"]
def paragraph4 : List String := ["מחתה", "אצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "הואיל", "ולא", "שכיחא", "ומעתרא", "נתקין", "לה", "פייס", "בפני", "עצמה", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev lots118 (combined separateOthers : Bool) := if combined then 1 else if separateOthers then 2 else 1

theorem textualCase  :
    ((words.drop 2).take 11 = ["דוקא", "מחתה", "וקטרת", "דחדא", "עבודה", "היא", "אבל", "שאר", "עבודות", "בעי", "פייס"]) ∧
    (lots118 true true = 1 ∧ lots118 false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 10 = ["הואיל", "ולא", "שכיחא", "ומעתרא", "נתקין", "לה", "פייס", "בפני", "עצמה", "קמ\"ל"]) ∧
    (lots118 true false = lots118 true true ∧ lots118 false false ≠ lots118 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCoalPanAndTheScopeOfTheLottery
