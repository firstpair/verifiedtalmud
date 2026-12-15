import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:4. Model the expectation asserted by the attendants upon seeing the intended rescue of Moses. The outside flag describes general compliance. The attendants describe an obligation and accuse the daughter of violating it before Gabriel intervenes. Distinguish an expectation from actual compliance. -/
namespace Talmud.TheHouseholdAppealAtTheArk
open Catalog

def words : List String := ["(שמות", "ב,", "ה)", "ותרא", "את", "התיבה", "בתוך", "הסוף", "כיון", "דחזו", "דקא", "בעו", "לאצולי", "למשה", "אמרו", "לה", "גבירתנו", "מנהגו", "של", "עולם", "מלך", "בשר", "ודם", "גוזר", "גזירה", "אם", "כל", "העולם", "כולו", "אין", "מקיימין", "אותה", "בניו", "ובני", "ביתו", "מקיימין", "אותה", "ואת", "עוברת", "על", "גזירת", "אביך", "בא", "גבריאל", "וחבטן", "בקרקע"]

abbrev expected (household outsidersComply : Bool) := household || outsidersComply

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 13).take 1 = ["למשה"]) else
  if p = «gabriel» then decide ((words.drop 43).take 1 = ["גבריאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «moses» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 25).take 12 = ["אם", "כל", "העולם", "כולו", "אין", "מקיימין", "אותה", "בניו", "ובני", "ביתו", "מקיימין", "אותה"]) ∧
    (expected true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 37).take 5 = ["ואת", "עוברת", "על", "גזירת", "אביך"] ∧
     (words.drop 42).take 2 = ["בא", "גבריאל"]) ∧
    (∃ actual : Bool, expected true false = true ∧ actual ≠ expected true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHouseholdAppealAtTheArk
