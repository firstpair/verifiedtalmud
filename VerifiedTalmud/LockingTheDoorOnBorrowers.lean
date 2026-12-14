import VerifiedTalmud.Catalog
/-! 7b:8. Valuing the land at its future price would lock the door on borrowers. The first flag says land is valued at the later price, the second that land is cheap at the time of payment. Had I kept my money I would buy land at today’s price; why must I take it at the higher price to come? Valued at the present price, he has no complaint. -/
namespace Talmud.LockingTheDoorOnBorrowers
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "א\"כ", "נעלת", "דלת", "בפני", "לוין", "דא\"ל", "אילו", "הוו", "לי", "זוזי", "הוה", "שקלי", "כדהשתא", "השתא", "דזוזי", "גבך", "אשקול", "כיוקרא", "דלקמיה"]

abbrev deterred (futurePrice landCheapNow : Bool) : Bool := futurePrice && landCheapNow

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 0).take 7 = ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 7).take 5 = ["א\"כ", "נעלת", "דלת", "בפני", "לוין"]) ∧
    (deterred true true = true ∧ deterred f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 13).take 7 = ["אילו", "הוו", "לי", "זוזי", "הוה", "שקלי", "כדהשתא"]) ∧
    (deterred false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LockingTheDoorOnBorrowers
