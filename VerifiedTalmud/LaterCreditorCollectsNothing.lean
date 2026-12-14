import VerifiedTalmud.Catalog
/-! 94a:4–5. The flags mark collection by a later creditor and an earlier creditor who claims it. All agree that what the later one collected is not kept. The flags mark concern that she will deplete the field and her having collected it. One Sage imposes an oath for that concern; the other has no such concern. Rav Naḥman reports it in Rabba bar Avuh’s name. -/
namespace Talmud.LaterCreditorCollectsNothing
open Catalog

def paragraph4 : List String := ["(אמר)", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "דכולי", "עלמא", "מה", "שגבה", "לא", "גבה", "והכא", "בחיישינן", "שמא", "תכסיף", "קמיפלגי"]
def paragraph5 : List String := ["מר", "סבר", "חיישינן", "שמא", "תכסיף", "ומר", "סבר", "לא", "חיישינן", "שמא", "תכסיף"]

def words : List String := paragraph4 ++ paragraph5
abbrev keeps (laterCreditor earlierClaims : Bool) := !(laterCreditor && earlierClaims)
abbrev oathImposed (concernDeplete collected : Bool) := concernDeplete && collected

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["ר\"נ"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 4 = ["מה", "שגבה", "לא", "גבה"]) ∧
    (keeps true true = false ∧ keeps l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 5 = ["מר", "סבר", "חיישינן", "שמא", "תכסיף"]) ∧
    (oathImposed true true = true ∧ oathImposed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LaterCreditorCollectsNothing
