import VerifiedTalmud.Catalog
/-! 4a:18–19. The flags mark an egg laid on the Sabbath and one laid on a festival. The flag marks a festival day, when Rav would not appoint an interpreter because of drunkenness. -/
namespace Talmud.EggsFromShabbatToFestival
open Catalog

def paragraph18 : List String := ["והתניא", "אחת", "ביצה", "שנולדה", "בשבת", "ואחת", "ביצה", "שנולדה", "ביום", "טוב", "אין", "מטלטלין", "אותה", "לא", "לכסות", "בה", "את", "הכלי", "ולא", "לסמוך", "בה", "כרעי", "המטה"]
def paragraph19 : List String := ["אושפיזכניה", "דרב", "פפא", "ואמרי", "לה", "ההוא", "גברא", "דאתא", "לקמיה", "דרב", "פפא", "הוו", "ליה", "הנך", "ביצים", "משבת", "ליום", "טוב", "אתא", "לקמיה", "אמר", "ליה", "מהו", "למכלינהו", "למחר", "אמר", "ליה", "זיל", "האידנא", "ותא", "למחר", "דרב", "לא", "מוקי", "אמורא", "עלויה", "מיומא", "טבא", "לחבריה", "משום", "שכרות"]

def words : List String := paragraph18 ++ paragraph19
abbrev movable (laidOnShabbat laidOnFestival : Bool) := !(laidOnShabbat || laidOnFestival)
abbrev rulesToday (festival : Bool) := !festival

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 24).take 2 = ["דרב", "פפא"]) else
  if p = «rav» then decide ((words.drop 54).take 2 = ["דרב", "לא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["אין", "מטלטלין", "אותה"]) ∧
    (movable s f = true ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 4 = ["זיל", "האידנא", "ותא", "למחר"]) ∧
    (rulesToday f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EggsFromShabbatToFestival
