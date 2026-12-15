import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:22. Giddel bar Manyumi stood before Rav Naḥman (taken as Rav Naḥman bar Ya’akov). Rav Naḥman erred; the English explains that he omitted the Shabbat addition, and the story continues on the next page. -/
namespace Talmud.GiddelBeforeRavNahman
open Catalog

def words : List String := ["גידל", "בר", "מניומי", "הוה", "קאי", "קמיה", "דרב", "נחמן", "טעה", "רב", "נחמן"]

abbrev stoodBefore (a b : Person) : Bool := decide (a = «giddel-b-manyumi») && decide (b = «rav-nachman-b-yaakov»)
abbrev erred (p : Person) : Bool := decide (p = «rav-nachman-b-yaakov»)

def inPassage (p : Person) : Bool :=
  if p = «giddel-b-manyumi» then decide ((words.drop 0).take 3 = ["גידל", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «giddel-b-manyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 8 = ["גידל", "בר", "מניומי", "הוה", "קאי", "קמיה", "דרב", "נחמן"]) ∧
    (stoodBefore «giddel-b-manyumi» «rav-nachman-b-yaakov» = true ∧ stoodBefore «rav-nachman-b-yaakov» «giddel-b-manyumi» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «giddel-b-manyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 3 = ["טעה", "רב", "נחמן"]) ∧
    (erred «rav-nachman-b-yaakov» = true ∧ ∀ p : Person, erred p = true → p = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.GiddelBeforeRavNahman
