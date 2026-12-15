import VerifiedTalmud.Catalog
/-! 64a:1–2. The flags mark that the Temple’s requirement has already been fulfilled and that the case requires desecrating Shabbat. For the select tenth of an ephah the requirement is unmet and Shabbat must be desecrated, so he may agree with the Rabbis. His ruling concerns the Paschal offering, where the requirement of the Most High is already fulfilled and no desecration of Shabbat is needed; there he does not follow the Rabbis. -/
namespace Talmud.PaschalNeedsMetOrUnmet
open Catalog

def paragraph1 : List String := ["אימא", "לך", "כרבנן", "סבירא", "ליה"]
def paragraph2 : List String := ["אי", "נמי", "עד", "כאן", "לא", "קאמר", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקא", "התם", "אלא", "דאיתעביד", "ליה", "צורך", "גבוה", "ולא", "צריך", "אחולי", "שבת", "אבל", "הכא", "דלא", "איתעביד", "ליה", "צורך", "גבוה", "וצריך", "לאחולי", "שבת", "אימא", "כרבנן", "סבירא", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev followsRabbis (needsMet needsDesecration : Bool) : Bool := !needsMet && needsDesecration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 12).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 0).take 5 = ["אימא", "לך", "כרבנן", "סבירא", "ליה"]) ∧
    (followsRabbis false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 21).take 8 = ["דאיתעביד", "ליה", "צורך", "גבוה", "ולא", "צריך", "אחולי", "שבת"]) ∧
    (followsRabbis true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PaschalNeedsMetOrUnmet
