import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30b:16. The first flag marks the examined arrow, the second a cut made without tearing. The first flag marks the concern of ḥalada, the second that they inspected the cut. -/
namespace Talmud.ArrowSlaughterOfABirdInFlight
open Catalog

def words : List String := ["רבא", "הוה", "בדיק", "ליה", "גירא", "לר'", "יונה", "בר", "תחליפא", "ושחט", "בה", "עופא", "בהדי", "דפרח", "ודלמא", "עביד", "חלדה", "חזינן"]

abbrev validArrowSlaughter (examined cutWithoutTearing : Bool) := examined && cutWithoutTearing
abbrev haladaChecked (concern inspected : Bool) := concern && inspected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "הוה", "בדיק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yona-b-tahlifa» then decide ((words.drop 6).take 3 = ["יונה", "בר", "תחליפא"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-yona-b-tahlifa» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["ושחט", "בה", "עופא", "בהדי", "דפרח"]) ∧
    (validArrowSlaughter true c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (participant «rabbi-yona-b-tahlifa» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["ודלמא", "עביד", "חלדה", "חזינן"]) ∧
    (haladaChecked true i = i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ArrowSlaughterOfABirdInFlight
