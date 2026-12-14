import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52b:18. He came out to honor Rav Pappa and took leave at the entrance of Abba of Sura’s house. The first flag marks the entrance, the second an invitation in. Rav Pappa asked him to enter, so the leave-taking at the door did not stand. -/
namespace Talmud.EscortAtTheDoorOfAbbaSura
open Catalog

def words : List String := ["רב", "פפא", "איעסק", "ליה", "לבריה", "בי", "אבא", "סוראה", "אזיל", "למיכתב", "לה", "כתובתה", "שמע", "יהודה", "בר", "מרימר", "נפק", "אתא", "איתחזי", "ליה", "כי", "מטו", "לפיתחא", "הוה", "קא", "מפטר", "מיניה", "אמר", "ליה", "ניעול", "מר", "בהדאי"]

abbrev escortEnds (atEntrance invitedIn : Bool) := atEntrance && !invitedIn

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «yehudah-b-mareimar» then decide ((words.drop 13).take 3 = ["יהודה", "בר", "מרימר"]) else
  if p = «abba-sura» then decide ((words.drop 6).take 2 = ["אבא", "סוראה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «yehudah-b-mareimar» = true ∧
     inPassage «abba-sura» = true ∧
     (words.drop 20).take 7 = ["כי", "מטו", "לפיתחא", "הוה", "קא", "מפטר", "מיניה"]) ∧
    (escortEnds true i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «yehudah-b-mareimar» = true ∧
     inPassage «abba-sura» = true ∧
     (words.drop 27).take 5 = ["אמר", "ליה", "ניעול", "מר", "בהדאי"]) ∧
    (escortEnds a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EscortAtTheDoorOfAbbaSura
