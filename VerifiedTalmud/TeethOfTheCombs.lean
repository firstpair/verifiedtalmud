import VerifiedTalmud.Catalog
/-! 43a:8–9. The first flag marks a tooth removed with its handle, the second preparation for a lamp or for stretching. With its handle it is a utensil at once; without it, only once prepared. The first flag marks a thick tooth, the second preparation. A thick tooth is usable at once; a thin one needs preparation (reading of thick and thin assumed). -/
namespace Talmud.TeethOfTheCombs
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "ומאי", "קושיא", "דלמא", "הא", "בקתייהו", "הא", "בלא", "קתייהו"]
def paragraph9 : List String := ["א\"ר", "פפא", "ומאי", "קושיא", "ודלמא", "הא", "בקטינתא", "הא", "באלימתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev isUtensil (withHandle prepared : Bool) : Bool := withHandle || prepared
abbrev isUtensilThick (thick prepared : Bool) : Bool := thick || prepared

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "ומאי"]) else
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["א\"ר", "פפא", "ומאי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 5 = ["הא", "בקתייהו", "הא", "בלא", "קתייהו"]) ∧
    (isUtensil true p = true ∧ isUtensil false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 4 = ["הא", "בקטינתא", "הא", "באלימתא"]) ∧
    (isUtensilThick true p = true ∧ isUtensilThick false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TeethOfTheCombs
