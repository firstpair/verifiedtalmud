import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71b:7–8. The flag marks that the head emerged from the corridor of the womb. The baby counts as born once the head is out, though only fit for circumcision when fully out. The flags mark that the baby is outside in the air and that its closed passages opened. Once in the air, a baby cannot live even an hour unless the mouth opens and the navel closes. -/
namespace Talmud.HeadOutOfTheCorridor
open Catalog

def paragraph7 : List String := ["רב", "שרביא", "אמר", "כגון", "שהוציא", "ראשו", "חוץ", "לפרוזדור"]
def paragraph8 : List String := ["ומי", "חיי", "והתניא", "כיון", "שיצא", "לאויר", "העולם", "נפתח", "הסתום", "ונסתם", "הפתוח", "שאלמלא", "כן", "אין", "יכול", "לחיות", "אפילו", "שעה", "אחת"]

def words : List String := paragraph7 ++ paragraph8
abbrev bornForTheLaw (headOut : Bool) : Bool := headOut
abbrev canLive (outside openedUp : Bool) : Bool := !outside || openedUp

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 1).take 1 = ["שרביא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 3).take 5 = ["כגון", "שהוציא", "ראשו", "חוץ", "לפרוזדור"]) ∧
    (bornForTheLaw true = true ∧ bornForTheLaw h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 15).take 4 = ["נפתח", "הסתום", "ונסתם", "הפתוח"]) ∧
    (canLive true false = false ∧ canLive true true = true ∧ canLive false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HeadOutOfTheCorridor
