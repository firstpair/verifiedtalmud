import VerifiedTalmud.Catalog
/-! 43b:5–9. The flags mark Rabbi Yishmael’s view, a moist discharge, and one that can block the organ. The Rabbis read “his flesh be stopped” as teaching that only a moist discharge imparts impurity; Rabbi Yishmael derives moistness from “run” and also requires a quantity that blocks the organ. Plain Rabbi Yishmael, a Tanna, is taken as Rabbi Yishmael ben Elisha; Rabbi Simai is named as his source for the count. The Rabbis count three terms in the verse, so three sightings oblige an offering (status 2); two sightings defile couch and seat without an offering (status 1); one sighting does neither. -/
namespace Talmud.EmissionsCountedFromTheZavVerse
open Catalog

def paragraph5 : List String := ["מ\"ט", "דרבי", "ישמעאל", "דאמר", "קרא", "או", "החתים", "בשרו", "מזובו"]
def paragraph6 : List String := ["ורבנן", "ההוא", "מבעי", "ליה", "לח", "מטמא", "ואינו", "מטמא", "יבש"]
def paragraph7 : List String := ["ורבי", "ישמעאל", "ההוא", "מרר", "נפקא"]
def paragraph8 : List String := ["ורבנן", "ההוא", "למנינא", "הוא", "דאתא", "זובו", "חדא", "רר", "בשרו", "תרי", "את", "זובו", "תלת", "לימד", "על", "זב", "בעל", "שלש", "ראיות", "שחייב", "בקרבן"]
def paragraph9 : List String := ["או", "החתים", "בשרו", "מזובו", "טמא", "מקצת", "זובו", "טמא", "לימד", "על", "זב", "בעל", "שתי", "ראיות", "שמטמא", "משכב", "ומושב", "ורבי", "ישמעאל", "מנינא", "מנא", "ליה", "נפקא", "ליה", "מדרבי", "סימאי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev defilesBy (ishmaelView moist blocking : Bool) := moist && (!ishmaelView || blocking)
abbrev zavStatus (sightings : Nat) : Nat := if 3 ≤ sightings then 2 else if sightings = 2 then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["דרבי", "ישמעאל"]) else
  if p = «rebbi-simai» then decide ((words.drop 68).take 2 = ["מדרבי", "סימאי"]) else
  false

theorem textualCase (i b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 9).take 9 = ["ורבנן", "ההוא", "מבעי", "ליה", "לח", "מטמא", "ואינו", "מטמא", "יבש"]) ∧
    (defilesBy false true false = true ∧ defilesBy true true false = false ∧ defilesBy true true true = true ∧ defilesBy i false b = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 28).take 8 = ["זובו", "חדא", "רר", "בשרו", "תרי", "את", "זובו", "תלת"]) ∧
    (zavStatus 3 = 2 ∧ zavStatus 2 = 1 ∧ zavStatus 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EmissionsCountedFromTheZavVerse
