import VerifiedTalmud.Catalog
/-! 76a:11–13. Compare the two strict severity rankings. The first objection uses the greater severity of the sanction for his mother. Equal treatment loses the daughter versus daughter-in-law distinction. Test both objections without deriving a new sanction. -/
namespace Talmud.TwoObjectionsToTheLocalPenaltyAnalogy
open Catalog

def paragraph11 : List String := ["ולמ\"ד", "דון", "מינה", "ואוקי", "באתרה", "מה", "הוא", "כלתו", "אסורה", "אף", "היא", "כלתה", "אסורה", "ואוקי", "באתרה", "התם", "הוא", "דבסקילה", "אבל", "הכא", "בשרפה", "כדאשכחן", "באמה"]
def paragraph12 : List String := ["למ\"ד", "סקילה", "חמורה", "איכא", "למיפרך", "מה", "להוא", "שכן", "אמו", "בסקילה", "תאמר", "בהיא", "שאמה", "בשרפה"]
def paragraph13 : List String := ["ועוד", "מה", "הוא", "חלקת", "בו", "בין", "בתו", "לכלתו", "אף", "היא", "תחלוק", "בה", "בין", "בתה", "לכלתה", "ולמ\"ד", "נמי", "שרפה", "חמורה", "מהאי", "קושיא", "לא", "נידונין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev first (stoningHigher : Bool) := stoningHigher
abbrev survives (stoningHigher distinguishes : Bool) := !first stoningHigher && distinguishes

theorem textualCase (s : Bool) :
    ((words.drop 1).take 4 = ["דון", "מינה", "ואוקי", "באתרה"] ∧
     (words.drop 23).take 5 = ["למ\"ד", "סקילה", "חמורה", "איכא", "למיפרך"]) ∧
    (survives s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 45).take 7 = ["אף", "היא", "תחלוק", "בה", "בין", "בתה", "לכלתה"] ∧
     (words.drop 52).take 8 = ["ולמ\"ד", "נמי", "שרפה", "חמורה", "מהאי", "קושיא", "לא", "נידונין"]) ∧
    (survives s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoObjectionsToTheLocalPenaltyAnalogy
