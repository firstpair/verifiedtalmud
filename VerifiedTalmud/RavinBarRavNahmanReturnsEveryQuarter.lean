import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94b:11–12. There the principal is certainly permitted and only the interest is not; here one cannot know that the whole was not mixed. He returns not only the surplus but all the quarters, the whole of what he received. The text writes his father’s name as ר״נ, Rav Naḥman. -/
namespace Talmud.RavinBarRavNahmanReturnsEveryQuarter
open Catalog

def paragraph11 : List String := ["הכי", "השתא", "התם", "ודאי", "קרנא", "דהתירא", "הוא", "הכא", "מי", "יימר", "דכוליה", "לא", "ערובי", "עריב"]
def paragraph12 : List String := ["ת\"ש", "דתני", "רבין", "בר", "ר\"נ", "לא", "את", "המותר", "בלבד", "הוא", "מחזיר", "אלא", "מחזיר", "לו", "את", "כל", "הרבעין", "כולן", "אלמא", "היכא", "דבעי", "אהדורי", "כולה", "מהדר"]

def words : List String := paragraph11 ++ paragraph12
abbrev principalPermitted (interestLoan : Bool) (mixed : Bool) : Bool := interestLoan && !mixed
abbrev returned (all : Bool) (surplus total : Nat) : Nat := if all then total else surplus

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-nahman» then decide ((words.drop 16).take 1 = ["רבין"]) else
  false

theorem textualCase  :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 2).take 5 = ["התם", "ודאי", "קרנא", "דהתירא", "הוא"]) ∧
    (principalPermitted true false = true ∧ principalPermitted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 19).take 13 = ["לא", "את", "המותר", "בלבד", "הוא", "מחזיר", "אלא", "מחזיר", "לו", "את", "כל", "הרבעין", "כולן"]) ∧
    (returned true 1 4 = 4 ∧ returned false 1 4 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinBarRavNahmanReturnsEveryQuarter
