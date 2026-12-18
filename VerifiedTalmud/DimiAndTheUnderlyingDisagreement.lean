import VerifiedTalmud.Catalog
/-! 30b:6. Rav Dimi at 30a:14 answers Abaye, who cites Rabba bar bar Hana in Rabbi Yohanan’s name at 30b:1. Model recognition of a chosen designation in the first or second expression under the rival readings of Rabbi Meir and Rabbi Yose. Hold both expressions fixed and reverse their order. In this model the union reading is invariant. -/
namespace Talmud.DimiAndTheUnderlyingDisagreement
open Catalog

def words : List String := ["אמר", "ליה", "הוא", "אמר", "לא", "פליגי", "ואנא", "אמינא", "פליגי"]

def context30ap14 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "מאיר", "בשיטת", "רבי", "יהודה", "אמרה", "דאמר", "תפוס", "לשון", "ראשון"]
def context30bp1 : List String := ["אמר", "ליה", "אביי", "והא", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כי", "מגעת", "להו", "רבי", "מאיר", "ורבי", "יוסי", "בהדי", "הדדי", "לא", "פליגי"]
abbrev first2104 (firstOnly first second : Bool) := first || (!firstOnly && second)
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context30ap14.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «abaye» then decide ((context30bp1.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context30bp1.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context30bp1.drop 8).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((context30bp1.drop 13).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context30bp1.drop 15).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 7 = ["הוא", "אמר", "לא", "פליגי", "ואנא", "אמינא", "פליגי"]) ∧
    (first2104 true f s ≠ first2104 false f s ↔ f = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (p f s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 7 = ["הוא", "אמר", "לא", "פליגי", "ואנא", "אמינא", "פליגי"]) ∧
    (first2104 p f s ≠ first2104 p s f ↔ p = true ∧ f ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> cases s <;> decide

end Talmud.DimiAndTheUnderlyingDisagreement
