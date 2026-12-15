import VerifiedTalmud.Catalog
/-! 100b:5. The flags mark hearing kiddush and drinking its wine; the number counts what is still owed. Rav says they have not fulfilled the duty of wine, since they did not drink, so one duty remains. Rav says they have fulfilled kiddush, so at most the wine remains whatever they drank; Shmuel’s contrary view follows in the next paragraph. -/
namespace Talmud.KiddushInTheSynagogue
open Catalog

def words : List String := ["אותם", "בני", "אדם", "שקידשו", "בבית", "הכנסת", "אמר", "רב", "ידי", "יין", "לא", "יצאו", "ידי", "קידוש", "יצאו", "ושמואל", "אמר"]

abbrev remainingDuties (heardKiddush drankWine : Bool) : Nat := (if heardKiddush then 0 else 1) + (if drankWine then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "ידי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["ידי", "יין", "לא", "יצאו"]) ∧
    (remainingDuties true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 3 = ["ידי", "קידוש", "יצאו"]) ∧
    (remainingDuties true w ≤ 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.KiddushInTheSynagogue
