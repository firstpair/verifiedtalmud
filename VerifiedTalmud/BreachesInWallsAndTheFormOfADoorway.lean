import VerifiedTalmud.Catalog
/-! 11a:7–9. No: like a gap over ten cubits in an alleyway, it is not permitted by a doorway frame; the second flag marks the excess breach. Only when the standing wall exceeds the breached part, whatever the openings. -/
namespace Talmud.BreachesInWallsAndTheFormOfADoorway
open Catalog

def paragraph7 : List String := ["מ\"ט", "הואיל", "ויותר", "מעשר", "אוסר", "במבוי", "ופרוץ", "מרובה", "על", "העומד", "אוסר", "בחצר", "מה", "יותר", "מעשר", "האוסר", "במבוי", "אינו", "ניתר", "בצורת", "הפתח", "אף", "פרוץ", "מרובה", "על", "העומד", "האוסר", "בחצר", "אינו", "ניתר", "בצורת", "הפתח"]
def paragraph8 : List String := ["מה", "ליותר", "מעשר", "האוסר", "במבוי", "שכן", "לא", "התרת", "בו", "אצל", "פסי", "ביראות", "לר\"מ", "תאמר", "בפרוץ", "מרובה", "על", "העומד", "האוסר", "בחצר", "שכן", "התרת", "אצל", "פסי", "ביראות", "לדברי", "הכל"]
def paragraph9 : List String := ["לימא", "מסייע", "ליה", "דפנות", "הללו", "שרובן", "פתחים", "וחלונות", "מותר", "ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev permittedByDoorway (overTen breachExceeds : Bool) := !overTen && !breachExceeds
abbrev wallsPermitted (standingExceeds mostlyOpenings : Bool) := standingExceeds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 44).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 11 = ["אף", "פרוץ", "מרובה", "על", "העומד", "האוסר", "בחצר", "אינו", "ניתר", "בצורת", "הפתח"]) ∧
    (permittedByDoorway t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 68).take 6 = ["ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]) ∧
    (wallsPermitted true o = true ∧ wallsPermitted false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BreachesInWallsAndTheFormOfADoorway
