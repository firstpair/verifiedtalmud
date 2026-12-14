import VerifiedTalmud.Catalog
/-! 117b:8–9. The first flag marks a wealthy keeper, the second that he handed the cup over. If he is wealthy the thieves came for him, so he saved himself with another’s property and pays; otherwise they came for the cup. The first flag marks money set aside for redeeming captives. Handing it over to save himself is itself a redemption of a captive, so he is exempt. -/
namespace Talmud.ThievesAndTheDeposit
open Catalog

def paragraph8 : List String := ["ההוא", "גברא", "דהוה", "מפקיד", "ליה", "כסא", "דכספא", "סליקו", "גנבי", "עילויה", "שקלה", "יהבה", "להו", "אתא", "לקמיה", "דרבה", "פטריה", "א\"ל", "אביי", "האי", "מציל", "עצמו", "בממון", "חבירו", "הוא", "אלא", "אמר", "רב", "אשי", "חזינן", "אי", "איניש", "אמיד", "הוא", "אדעתא", "דידיה", "אתו", "ואי", "לא", "אדעתא", "דכספא", "אתו:"]
def paragraph9 : List String := ["ההוא", "גברא", "דהוה", "מפקיד", "גביה", "ארנקא", "דפדיון", "שבויים", "סליקו", "גנבי", "עילויה", "שקלה", "יהבה", "ניהלייהו", "אתא", "לקמיה", "דרבא", "פטריה", "א\"ל", "אביי", "והא", "מציל", "עצמו", "בממון", "חבירו", "הוא", "א\"ל", "אין", "לך", "פדיון", "שבויים", "גדול", "מזה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev keeperPays (keeperWealthy handedOver : Bool) : Bool := handedOver && keeperWealthy
abbrev ransomKeeperPays (captivesFund handedOver : Bool) : Bool := handedOver && !captivesFund

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 2 = ["דרבה", "פטריה"]) else
  if p = «abaye» then decide ((words.drop 17).take 3 = ["א\"ל", "אביי", "האי"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 4 = ["אלא", "אמר", "רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 58).take 2 = ["דרבא", "פטריה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["חזינן", "אי", "איניש", "אמיד", "הוא", "אדעתא", "דידיה", "אתו"]) ∧
    (keeperPays true true = true ∧ keeperPays false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 69).take 5 = ["אין", "לך", "פדיון", "שבויים", "גדול"]) ∧
    (ransomKeeperPays true h = false ∧ ransomKeeperPays false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThievesAndTheDeposit
