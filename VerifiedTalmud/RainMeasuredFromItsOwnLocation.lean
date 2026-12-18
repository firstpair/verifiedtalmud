import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 45b:14–15. The rainwater has two thousand cubits in each direction. Distance is measured from the water in cubits. He expects the range of the townspeople rather than a separate distance in each direction. The two phrases distinguish the proposed readings. -/
namespace Talmud.RainMeasuredFromItsOwnLocation
open Catalog

def paragraph14 : List String := ["כי", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "הכי", "קאמר", "רב", "ספרא", "והכי", "אהדרי", "ליה", "אמר", "ליה", "ואמאי", "לא", "תימא", "ליה", "מגופה", "אי", "סלקא", "דעתך", "גשמים", "הסמוכין", "לעיר", "עסקינן", "האי", "יש", "להן", "אלפים", "אמה", "לכל", "רוח"]
def paragraph15 : List String := ["הא", "כרגלי", "אנשי", "אותה", "העיר", "מיבעיא", "ליה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev inRange (distance : Nat) := decide (distance ≤ 2000)
abbrev predictedWords (townAcquires : Bool) := if townAcquires then "townspeople" else "each direction"

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["דרב", "יוסף"]) else
  if p = «rav-safra» then decide ((words.drop 8).take 2 = ["רב", "ספרא"]) else
  false

def attribution10 : List String := ["יתיב", "אביי", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "רב", "ספרא", "לאביי", "ודילמא", "בגשמים", "הסמוכין", "לעיר", "עסקינן", "ואנשי", "אותה", "העיר", "דעתם", "עילייהו"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution10.drop 0).take 2 = ["יתיב", "אביי"]) else
  false

theorem textualCase  :
    (participant «abaye» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 8).take 2 = ["רב", "ספרא"] ∧
     (words.drop 28).take 6 = ["יש", "להן", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (inRange 2000 = true ∧ inRange 2001 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (participant «abaye» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 34).take 7 = ["הא", "כרגלי", "אנשי", "אותה", "העיר", "מיבעיא", "ליה:"]) ∧
    (predictedWords t = "each direction" ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RainMeasuredFromItsOwnLocation
