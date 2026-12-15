import VerifiedTalmud.Catalog
/-! 6a:1–3. The first flag says an animal is whole, the second that Noah is whole. Had Noah been a tereifa, the instruction would be: bring ones like you, not whole ones; the animals match Noah. The function gives the one the verse calls complete: Noah. -/
namespace Talmud.NoahAsTheMeasureOfTheAnimals
open Catalog

def paragraph1 : List String := ["אלא", "למ\"ד", "טריפה", "יולדת", "מאי", "איכא", "למימר", "אמר", "קרא", "אתך", "בדומין", "לך", "ודלמא", "נח", "גופיה", "טריפה", "הוה", "תמים", "כתיב", "ביה"]
def paragraph2 : List String := ["ודלמא", "תמים", "בדרכיו", "היה", "צדיק", "כתיב", "ביה"]
def paragraph3 : List String := ["דלמא", "תמים", "בדרכיו", "צדיק", "במעשיו", "הוה", "לא", "ס\"ד", "דנח", "גופיה", "טריפה", "הואי", "דאי", "ס\"ד", "דנח", "טריפה", "הוה", "א\"ל", "רחמנא", "כוותך", "עייל", "שלמין", "לא", "תעייל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fitForArk (animalWhole noahWhole : Bool) : Bool := animalWhole == noahWhole
abbrev describedWhole (verse : Bool) : Option Person := if verse then some «noah» else none

def inPassage (p : Person) : Bool :=
  if p = «noah» then decide ((words.drop 13).take 1 = ["נח"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «noah» = true ∧
     (words.drop 46).take 5 = ["כוותך", "עייל", "שלמין", "לא", "תעייל"]) ∧
    (fitForArk w true = w ∧ fitForArk w false = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «noah» = true ∧
     (words.drop 17).take 3 = ["תמים", "כתיב", "ביה"]) ∧
    (describedWhole true = some «noah» ∧ describedWhole false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoahAsTheMeasureOfTheAnimals
