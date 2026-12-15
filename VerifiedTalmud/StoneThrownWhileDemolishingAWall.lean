import VerifiedTalmud.Catalog
/-! 32b:14–15. The objection: throwing into the public domain is near deliberate, yet he is exiled. Rav Shmuel bar Yitzḥak answers that he was demolishing his wall. The first flag marks near-deliberate negligence, the second demolition of his own wall. An unwitting killing that is not near deliberate leads to exile whether or not he was demolishing a wall. -/
namespace Talmud.StoneThrownWhileDemolishingAWall
open Catalog

def paragraph14 : List String := ["מיתיבי", "הזורק", "את", "האבן", "לרה\"ר", "והרג", "הרי", "זה", "גולה", "והא", "הכא", "דשוגג", "קרוב", "למזיד", "הוא", "דאיבעי", "ליה", "אסוקי", "אדעתיה", "דברה\"ר", "שכיחי", "אינשי", "וקתני", "הרי", "זה", "גולה"]
def paragraph15 : List String := ["אמר", "רב", "שמואל", "בר", "יצחק", "בסותר", "את", "כותלו"]

def words : List String := paragraph14 ++ paragraph15
abbrev exiled (nearDeliberate demolishingWall : Bool) : Bool := !nearDeliberate || demolishingWall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 26).take 5 = ["אמר", "רב", "שמואל", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 6).take 3 = ["הרי", "זה", "גולה"]) ∧
    (exiled true true = true ∧ exiled true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 31).take 3 = ["בסותר", "את", "כותלו"]) ∧
    (exiled false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.StoneThrownWhileDemolishingAWall
