import VerifiedTalmud.Catalog
/-! 87b:9–10. About what causes him a loss; not about injury money, which comes from outside with bodily pain. The flags mark a loss to the father and pain to the child. A gain from outside without bodily pain is something he is particular about. -/
namespace Talmud.FatherTakesWindfallsNotInjuryMoney
open Catalog

def paragraph9 : List String := ["אמרי", "כי", "קא", "קפיד", "במידי", "דקא", "חסר", "במידי", "דאתא", "מעלמא", "לא", "קפיד"]
def paragraph10 : List String := ["והא", "מציאה", "דמעלמא", "קאתי", "להו", "וקא", "קפיד", "אמרי", "רווחא", "דקאתי", "להו", "מעלמא", "ולית", "להו", "צערא", "דגופייהו", "בגווה", "קפיד", "אבל", "חבלה", "דאית", "להו", "צערא", "דגופייהו", "ומעלמא", "קאתי", "להו", "לא", "קפיד"]

def words : List String := paragraph9 ++ paragraph10
abbrev fatherClaims (lossToFather bodilyPain : Bool) : Bool := lossToFather || !bodilyPain

theorem textualCase (p : Bool) :
    ((words.drop 1).take 6 = ["כי", "קא", "קפיד", "במידי", "דקא", "חסר"]) ∧
    (fatherClaims true p = true ∧ fatherClaims false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 20).take 10 = ["רווחא", "דקאתי", "להו", "מעלמא", "ולית", "להו", "צערא", "דגופייהו", "בגווה", "קפיד"]) ∧
    (fatherClaims false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherTakesWindfallsNotInjuryMoney
