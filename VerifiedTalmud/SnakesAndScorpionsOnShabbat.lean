import VerifiedTalmud.Catalog
/-! 121b:6–7. The second flag selects the view of the Sages, stated by Rava bar Rav Huna, against that of the pious. He is linked to the catalog’s Rabba bar Rav Huna. They had come to kill him and a miracle was done for him. Ulla, or Rabba bar bar Ḥana, limits this in the name of Rabbi Yoḥanan to when they brushed against him. -/
namespace Talmud.SnakesAndScorpionsOnShabbat
open Catalog

def paragraph6 : List String := ["תני", "תנא", "קמיה", "דרבא", "בר", "רב", "הונא", "ההורג", "נחשים", "ועקרבים", "בשבת", "אין", "רוח", "חסידים", "נוחה", "הימנו", "א\"ל", "ואותן", "חסידים", "אין", "רוח", "חכמים", "נוחה", "מהם", "ופליגא", "דרב", "הונא", "דרב", "הונא", "חזייה", "לההוא", "גברא", "דקא", "קטיל", "זיבורא", "א\"ל", "שלימתינהו", "לכולהו"]
def paragraph7 : List String := ["ת\"ר", "נזדמנו", "לו", "נחשים", "ועקרבים", "הרגן", "בידוע", "שנזדמנו", "לו", "להורגן", "לא", "הרגן", "בידוע", "שנזדמנו", "להורגו", "ונעשה", "לו", "נס", "מן", "השמים", "אמר", "עולא", "ואיתימא", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "בנישופין", "בו"]

def words : List String := paragraph6 ++ paragraph7
abbrev pleased (kills sagesView : Bool) : Bool := kills == sagesView
abbrev sentToKillHim (met killed : Bool) : Bool := met && !killed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 4 = ["דרבא", "בר", "רב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 27).take 3 = ["דרב", "הונא", "חזייה"]) else
  if p = «ulla» then decide ((words.drop 58).take 3 = ["אמר", "עולא", "ואיתימא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 61).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 66).take 3 = ["יוחנן", "בנישופין", "בו"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["אין", "רוח", "חסידים", "נוחה", "הימנו"] ∧
     (words.drop 17).take 7 = ["ואותן", "חסידים", "אין", "רוח", "חכמים", "נוחה", "מהם"]) ∧
    (pleased true false = false ∧ pleased true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 10 = ["לא", "הרגן", "בידוע", "שנזדמנו", "להורגו", "ונעשה", "לו", "נס", "מן", "השמים"]) ∧
    (sentToKillHim true false = true ∧ sentToKillHim true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnakesAndScorpionsOnShabbat
