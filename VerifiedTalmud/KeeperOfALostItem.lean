import VerifiedTalmud.Catalog
/-! 56b:10–11. The first flag marks the benefit of being exempt from giving bread to the poor while busy with the commandment, the second the Torah’s binding him against his will. Rabbah sees no benefit and counts him unpaid. Either reason makes him a paid bailee; without both he would be unpaid. -/
namespace Talmud.KeeperOfALostItem
open Catalog

def paragraph10 : List String := ["רבה", "אמר", "כשומר", "חנם", "דמי", "מאי", "הנאה", "קא", "מטי", "ליה", "רב", "יוסף", "אמר", "כש\"ש", "דמי", "בההיא", "הנאה", "דלא", "בעיא", "למיתבי", "ליה", "ריפתא", "לעניא", "הוי", "כש\"ש"]
def paragraph11 : List String := ["איכא", "דמפרשי", "הכי", "רב", "יוסף", "אמר", "כש\"ש", "דמי", "כיון", "דרחמנא", "שעבדיה", "בעל", "כורחיה", "הלכך", "כש\"ש", "דמי"]

def words : List String := paragraph10 ++ paragraph11
abbrev paidBaileeYosef (exemptFromCharity forcedByTorah : Bool) := exemptFromCharity || forcedByTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["רבה", "אמר", "כשומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 3 = ["רב", "יוסף", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 8 = ["בההיא", "הנאה", "דלא", "בעיא", "למיתבי", "ליה", "ריפתא", "לעניא"]) ∧
    (paidBaileeYosef true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 33).take 5 = ["כיון", "דרחמנא", "שעבדיה", "בעל", "כורחיה"]) ∧
    (paidBaileeYosef e true = true ∧ (paidBaileeYosef e f = false ↔ (e = false ∧ f = false))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.KeeperOfALostItem
