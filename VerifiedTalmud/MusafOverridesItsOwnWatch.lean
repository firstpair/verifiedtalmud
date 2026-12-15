import VerifiedTalmud.Catalog
/-! 28b:3–4. Rabbi Yosei (the Tanna, rabbi-yose-b-chalafta) says such a day has a watch. The flags mark a day with an additional offering and the watch of the closing prayer. He must mean the watch of the closing prayer: the additional offering overrides its own watch but not another’s. -/
namespace Talmud.MusafOverridesItsOwnWatch
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "איכא", "ר'", "יוסי", "דקאי", "כוותך", "דתניא", "ר'", "יוסי", "אומר", "כל", "יום", "שיש", "בו", "מוסף", "יש", "בו", "מעמד", "מעמד", "דמאי", "אילימא", "מעמד", "דשחרית", "הא", "תנא", "קמא", "נמי", "הכי", "קאמר", "אלא", "מעמד", "דמוסף", "דידיה", "נמי", "לא", "דחי"]
def paragraph4 : List String := ["אלא", "דמנחה", "קרבן", "עצים", "דחי", "אלא", "לאו", "דנעילה", "שמע", "מינה", "דידיה", "דחי", "דלאו", "דידיה", "לא", "דחי", "שמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4
abbrev hasWatch (musafDay neilahWatch : Bool) : Bool := !(musafDay && neilahWatch)
abbrev sage : Person := «rabbi-yose-b-chalafta»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 8 = ["כל", "יום", "שיש", "בו", "מוסף", "יש", "בו", "מעמד"]) ∧
    (sage = «rabbi-yose-b-chalafta» ∧ hasWatch true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 6 = ["דידיה", "דחי", "דלאו", "דידיה", "לא", "דחי"]) ∧
    (hasWatch true true = false ∧ hasWatch false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MusafOverridesItsOwnWatch
