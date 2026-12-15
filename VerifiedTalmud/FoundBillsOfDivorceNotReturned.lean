import VerifiedTalmud.Catalog
/-! 18a:8–9. No, since the writer may have reconsidered and decided not to deliver them. Then they are given even after a long time: the first flag decides. -/
namespace Talmud.FoundBillsOfDivorceNotReturned
open Catalog

def paragraph8 : List String := ["מתני׳", "מצא", "גיטי", "נשים", "ושחרורי", "עבדים", "(קידושין", "כב", "ב)", "דייתיקי", "מתנה", "ושוברין", "הרי", "זה", "לא", "יחזיר", "שאני", "אומר", "כתובין", "היו", "ונמלך", "עליהן", "שלא", "לתנן:"]
def paragraph9 : List String := ["גמ׳", "טעמא", "דנמלך", "שלא", "לתנן", "הא", "אמר", "תנו", "נותנין", "ואפילו", "לזמן", "מרובה"]

def words : List String := paragraph8 ++ paragraph9
abbrev returns (ownerSaidGive maybeReconsidered : Bool) : Bool := ownerSaidGive || !maybeReconsidered

theorem textualCase  :
    ((words.drop 16).take 7 = ["שאני", "אומר", "כתובין", "היו", "ונמלך", "עליהן", "שלא"]) ∧
    (returns false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 29).take 7 = ["הא", "אמר", "תנו", "נותנין", "ואפילו", "לזמן", "מרובה"]) ∧
    (returns true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FoundBillsOfDivorceNotReturned
