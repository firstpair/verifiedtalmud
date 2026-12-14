import VerifiedTalmud.Catalog
/-! 6b:5–7. The first flag grants that a priest who seized the doubtful animal may keep it; the second lets it enter the pen for tithing. Animal tithe needs ten. Abaye limits the teaching to an owner with nine and the doubtful one. Rabba is taken as Rabba bar Naḥmani, Abaye’s teacher. -/
namespace Talmud.NineDoubtfulAnimals
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "חנניה", "לרבה", "תניא", "דמסייע", "לך", "הספיקות", "נכנסין", "לדיר", "להתעשר"]
def paragraph6 : List String := ["ואי", "ס\"ד", "תקפו", "כהן", "אין", "מוציאין", "אותו", "מידו", "אמאי", "נכנסין", "לדיר", "נמצא", "זה", "פוטר", "ממונו", "בממונו", "של", "כהן"]
def paragraph7 : List String := ["אמר", "ליה", "אביי", "אי", "משום", "הא", "לא", "תסייעיה", "למר", "הכא", "במאי", "עסקינן", "כגון", "דלית", "ליה", "אלא", "תשעה", "והוא", "דמה", "נפשך", "אי", "בר", "חיובא", "הוא", "שפיר", "קא", "מעשר", "אי", "לאו", "בר", "חיובא", "הוא", "תשעה", "לאו", "בר", "עשורי", "נינהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev shieldsWithPriestsProperty (priestMayKeep entersPen : Bool) := priestMayKeep && entersPen
abbrev tithable (animals : Nat) : Bool := decide (10 ≤ animals)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 32).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["לרבה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 7 = ["נמצא", "זה", "פוטר", "ממונו", "בממונו", "של", "כהן"]) ∧
    (shieldsWithPriestsProperty p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 43).take 4 = ["דלית", "ליה", "אלא", "תשעה"]) ∧
    (tithable 9 = false ∧ tithable 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineDoubtfulAnimals
