import VerifiedTalmud.Catalog
/-! 29b:11. Rabba replies to Abaye in the exchange from 29b:7. The pair records the levirate bond first and ordinary betrothal second under Rabba’s hypothesis. Allow either retention or loss of the earlier route to marriage. Rabba’s reply to Abaye leaves the two possibilities open with the same bond. -/
namespace Talmud.WhatRemainsOpenAfterMaamar
open Catalog

def words : List String := ["א\"ל", "שאני", "אומר", "כל", "העושה", "מאמר", "ביבמתו", "פרחה", "ממנו", "זיקת", "יבמין", "וחלה", "עליה", "זיקת", "אירוסין", "מאי"]

def context29bp7 : List String := ["בעי", "רבה", "מאמר", "לב\"ש", "נישואין", "עושה", "או", "אירוסין", "עושה", "אמר", "ליה", "אביי", "למאי", "הלכתא"]
abbrev bonds1753 (maamar : Bool) := (!maamar, maamar)
abbrev needsCanopy1753 (maamar residualRule : Bool) := (bonds1753 maamar).2 && !residualRule
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context29bp7.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((context29bp7.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["כל", "העושה", "מאמר", "ביבמתו"] ∧
     (words.drop 7).take 4 = ["פרחה", "ממנו", "זיקת", "יבמין"] ∧
     (words.drop 11).take 4 = ["וחלה", "עליה", "זיקת", "אירוסין"]) ∧
    (bonds1753 m = (false,true) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 5 = ["וחלה", "עליה", "זיקת", "אירוסין", "מאי"]) ∧
    (bonds1753 true = (false,true) ∧ needsCanopy1753 true true ≠ needsCanopy1753 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatRemainsOpenAfterMaamar
