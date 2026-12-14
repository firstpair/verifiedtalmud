import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:20. The paragraph breaks off at the end of the page, so only the opening report is modeled. The speaker and the witness of the event are the same person. -/
namespace Talmud.StandingBeforeRava
open Catalog

def words : List String := ["אמר", "רב", "נחמיה", "בריה", "דרב", "יוסף", "הוה", "קאימנא", "קמיה", "דרבא", "והוה", "קא"]

abbrev stoodBefore (p : Person) : Option Person := if p = «rav-nehemyah-b-rav-yosef» then some «rava» else none
abbrev reports (p : Person) : Bool := decide (p = «rav-nehemyah-b-rav-yosef»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nehemyah-b-rav-yosef» then decide ((words.drop 1).take 5 = ["רב", "נחמיה", "בריה", "דרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["הוה", "קאימנא", "קמיה", "דרבא"]) ∧
    (stoodBefore «rav-nehemyah-b-rav-yosef» = some «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nehemyah-b-rav-yosef» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "נחמיה", "בריה", "דרב", "יוסף"]) ∧
    (reports «rav-nehemyah-b-rav-yosef» = true ∧ ∀ p : Person, reports p = true → p = «rav-nehemyah-b-rav-yosef») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.StandingBeforeRava
