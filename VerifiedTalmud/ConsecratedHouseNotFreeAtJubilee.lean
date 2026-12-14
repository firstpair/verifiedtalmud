import VerifiedTalmud.Catalog
/-! 33a:13–14. The flags mark that the house was consecrated and that the Jubilee arrived. Abaye says it must be redeemed so that people do not say consecrated property goes out without redemption. Rav Zeira (written רב זעירא), who challenges, is left unnamed because the catalog has no entry with that spelling. The flags mark that the owner’s power in sale is weaker and that he is an Israelite. Then his power in consecration is weaker too. -/
namespace Talmud.ConsecratedHouseNotFreeAtJubilee
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רב", "זעירא", "מאי", "איריא", "גאלו", "אחר", "אפילו", "לא", "גאלו", "נמי", "אמר", "ליה", "אביי", "שלא", "יאמרו", "הקדש", "יוצא", "בלא", "פדיון"]
def paragraph14 : List String := ["מנלן", "מבן", "לוי", "מה", "בן", "לוי", "שיפה", "כחו", "בממכרו", "הורע", "כחו", "בהקדשו", "ישראל", "שהורע", "כחו", "בממכרו", "אין", "דין", "שהורע", "כחו", "בהקדשו"]

def words : List String := paragraph13 ++ paragraph14
abbrev needsRedemption (consecrated jubilee : Bool) : Bool := consecrated && jubilee
abbrev weakerConsecration (weakSale israelite : Bool) : Bool := weakSale && israelite

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (c j : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["הקדש", "יוצא", "בלא", "פדיון"]) ∧
    (needsRedemption c j = true ↔ c = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

theorem consequence (w i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 4 = ["ישראל", "שהורע", "כחו", "בממכרו"]) ∧
    (weakerConsecration w i = true ↔ w = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.ConsecratedHouseNotFreeAtJubilee
