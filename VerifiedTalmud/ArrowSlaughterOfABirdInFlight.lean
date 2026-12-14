import VerifiedTalmud.Catalog
/-! 30b:16. The first flag marks the examined arrow, the second a cut made without tearing. Rabbi Yona bar Taḥlifa, for whom he examined it, has no catalog entry. The first flag marks the concern of ḥalada, the second that they inspected the cut. -/
namespace Talmud.ArrowSlaughterOfABirdInFlight
open Catalog

def words : List String := ["רבא", "הוה", "בדיק", "ליה", "גירא", "לר'", "יונה", "בר", "תחליפא", "ושחט", "בה", "עופא", "בהדי", "דפרח", "ודלמא", "עביד", "חלדה", "חזינן"]

abbrev validArrowSlaughter (examined cutWithoutTearing : Bool) := examined && cutWithoutTearing
abbrev haladaChecked (concern inspected : Bool) := concern && inspected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "הוה", "בדיק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["ושחט", "בה", "עופא", "בהדי", "דפרח"]) ∧
    (validArrowSlaughter true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["ודלמא", "עביד", "חלדה", "חזינן"]) ∧
    (haladaChecked true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ArrowSlaughterOfABirdInFlight
