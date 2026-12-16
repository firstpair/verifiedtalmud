import VerifiedTalmud.Catalog
/-! 21b:1. A direct daughter-in-law belongs to the Torah prohibition. The proposed list instead concerns secondary relationships with a stopping point. The son’s line continues indefinitely under the baraita. The correction selects the daughter’s daughter-in-law. -/
namespace Talmud.WhichDaughterInLawHasALimit
open Catalog

def words : List String := ["דאורייתא", "היא", "דכתיב", "(ויקרא", "יח,", "טו)", "ערות", "כלתך", "לא", "תגלה", "אימא", "כלת", "בנו", "וכלת", "בנו", "יש", "לה", "הפסק", "והא", "תניא", "כלתו", "ערוה", "כלת", "בנו", "שניה", "וכן", "אתה", "אומר", "בבנו", "ובן", "בנו", "עד", "סוף", "כל", "הדורות", "אלא", "אימא", "כלת", "בתו"]

abbrev candidate489 (direct maleLine : Bool) := !direct && !maleLine

theorem textualCase  :
    ((words.drop 6).take 4 = ["ערות", "כלתך", "לא", "תגלה"] ∧
     (words.drop 10).take 3 = ["אימא", "כלת", "בנו"]) ∧
    (candidate489 true true = false ∧ candidate489 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 22).take 3 = ["כלת", "בנו", "שניה"] ∧
     (words.drop 31).take 8 = ["עד", "סוף", "כל", "הדורות", "אלא", "אימא", "כלת", "בתו"]) ∧
    (candidate489 false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhichDaughterInLawHasALimit
