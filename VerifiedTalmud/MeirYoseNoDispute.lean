import VerifiedTalmud.Catalog
/-! 30b:1. Each flag is the ruling of one sage on a given case. Abaye cites Rabba bar bar Ḥana in the name of Rabbi Yoḥanan that they do not disagree. Agreement is symmetric. -/
namespace Talmud.MeirYoseNoDispute
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "והא", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כי", "מגעת", "להו", "רבי", "מאיר", "ורבי", "יוסי", "בהדי", "הדדי", "לא", "פליגי"]

abbrev sameView (meir yose : Bool) := meir == yose

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 1 = ["יוסי"]) else
  false

theorem textualCase (m y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 4 = ["בהדי", "הדדי", "לא", "פליגי"]) ∧
    (sameView m y = true ↔ m = y) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

theorem consequence (m y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["כי", "מגעת", "להו", "רבי", "מאיר", "ורבי", "יוסי"]) ∧
    (sameView m y = sameView y m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

end Talmud.MeirYoseNoDispute
