import VerifiedTalmud.Catalog
/-! 31b:8. Drink 0 is wine, 1 beer. He drank neither the wine nor the beer brought to him. Wine for a trace of idolatrous libation, one step; beer for a trace of a trace, two steps. -/
namespace Talmud.TraceOfTheTraceInBeer
open Catalog

def words : List String := ["רב", "שמואל", "בר", "ביסנא", "איקלע", "למרגואן", "אייתו", "ליה", "חמרא", "ולא", "אשתי", "אייתו", "ליה", "שיכרא", "ולא", "אשתי", "בשלמא", "חמרא", "משום", "שימצא", "שיכרא", "משום", "מאי", "משום", "שימצא", "דשימצא"]

abbrev concernDepth (drink : Nat) : Nat := drink + 1
abbrev refrained (drink : Nat) : Bool := decide (concernDepth drink ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-bisna» then decide ((words.drop 0).take 4 = ["רב", "שמואל", "בר", "ביסנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shmuel-b-bisna» = true ∧
     (words.drop 6).take 10 = ["אייתו", "ליה", "חמרא", "ולא", "אשתי", "אייתו", "ליה", "שיכרא", "ולא", "אשתי"]) ∧
    (refrained 0 = true ∧ refrained 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shmuel-b-bisna» = true ∧
     (words.drop 23).take 3 = ["משום", "שימצא", "דשימצא"]) ∧
    (concernDepth 0 = 1 ∧ concernDepth 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TraceOfTheTraceInBeer
