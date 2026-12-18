import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97b:16. Rav Idi bar Avin asks Abaye at 97b:15. Read the reply through 98a:1, restricting attention to the two grounds for prohibition discussed there. Abaye distinguishes the chick case from an egg prohibited by species alone. Compare the broad test with his narrower explanation. -/
namespace Talmud.WhichEggImpartsFlavor
open Catalog

def words : List String := ["א\"ל", "הכא", "במאי", "עסקינן"]

def context97bp15 : List String := ["ביצה", "בששים", "ואין", "ביצה", "מן", "המנין:", "אמר", "ליה", "רב", "אידי", "בר", "אבין", "לאביי", "למימרא", "דיהבה", "טעמא", "והא", "אמרי", "אינשי", "כי", "מיא", "דביעי", "בעלמא"]
abbrev flavor2135 (chick uncleanSpecies : Bool) := (chick || uncleanSpecies) && chick
def inPassage (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((context97bp15.drop 8).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «abaye» then decide ((context97bp15.drop 12).take 1 = ["לאביי"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["א\"ל", "הכא", "במאי", "עסקינן"]) ∧
    (flavor2135 c u = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence (c u : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 3 = ["הכא", "במאי", "עסקינן"]) ∧
    ((c || u) ≠ flavor2135 c u ↔ c = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

end Talmud.WhichEggImpartsFlavor
