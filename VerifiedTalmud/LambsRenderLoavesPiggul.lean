import VerifiedTalmud.Catalog
/-! 15a:11–12. The flag says whether lambs render the loaves. Each is needed. -/
namespace Talmud.LambsRenderLoavesPiggul
open Catalog

def paragraph11 : List String := ["אלא", "הא", "דקתני", "הכבשים", "מפגלין", "את", "הלחם", "והלחם", "אינו", "מפגל", "את", "הכבשים", "לחם", "היכא", "אשכחן", "דאיקרי", "כבשים", "אלא", "(לאו)", "היינו", "טעמא", "לחם", "גלל", "תודה", "ואין", "תודה", "גלל", "דלחם", "לחם", "גלל", "דכבשים", "ואין", "כבשים", "גלל", "דלחם"]
def paragraph12 : List String := ["וצריכי", "דאי", "אשמעינן", "תודה", "התם", "הוא", "דכי", "מפגל", "בלחם", "לא", "מפגלא", "תודה", "משום", "דלא", "הוזקקו", "זה", "לזה", "בתנופה", "אבל", "כבשים", "דהוזקקו", "זה", "לזה", "בתנופה", "אימא", "כי", "מפגל", "בלחם", "ליפגלי", "נמי", "כבשים", "צריכא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev renders3291 (lambsToLoaves : Bool) : Bool := lambsToLoaves

theorem textualCase  :
    ((words.drop 3).take 9 = ["הכבשים", "מפגלין", "את", "הלחם", "והלחם", "אינו", "מפגל", "את", "הכבשים"]) ∧
    (renders3291 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 4 = ["וצריכי", "דאי", "אשמעינן", "תודה"]) ∧
    (renders3291 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambsRenderLoavesPiggul
