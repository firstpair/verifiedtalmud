import VerifiedTalmud.Catalog
/-! 169b:13–14. The first flag marks that the recipient returned the deed, the second that it was lost or stolen. If the gift lasts only while the deed is in his hand, a lost or stolen deed would cancel it too. The first flag marks the view that the contents of a deed pass by handing it over, the second that the deed was returned. Rabban Shimon ben Gamliel holds so, and the gift returns; the Rabbis do not. He is taken to be the Tanna of Usha, Rabban Shimon ben Gamliel (ii). -/
namespace Talmud.DeedReturnedAndTheLettersTransferred
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רבה", "אי", "הכי", "נגנב", "או", "אבד", "נמי"]
def paragraph14 : List String := ["אלא", "אמר", "רבה", "באותיות", "נקנות", "במסירה", "קמיפלגי", "רשב\"ג", "סבר", "אותיות", "נקנות", "במסירה", "ורבנן", "סברי", "אין", "אותיות", "נקנות", "במסירה"]

def words : List String := paragraph13 ++ paragraph14
abbrev giftCancelled (returned lostOrStolen : Bool) : Bool := returned || lostOrStolen
abbrev giftReturns (lettersByHanding returned : Bool) : Bool := lettersByHanding && returned

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["מתקיף", "לה", "רבה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (r l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["אי", "הכי", "נגנב", "או", "אבד", "נמי"]) ∧
    (giftCancelled r true = true ∧ giftCancelled false l = l) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 5 = ["רשב\"ג", "סבר", "אותיות", "נקנות", "במסירה"]) ∧
    (giftReturns true r = r ∧ giftReturns false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeedReturnedAndTheLettersTransferred
