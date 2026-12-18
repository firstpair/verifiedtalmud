import VerifiedTalmud.Catalog
/-! 32a:6. Psalms 29:1, “sons of the mighty”. Might and holiness from the following verses; three in all. -/
namespace Talmud.PatriarchsMightAndHoliness
open Catalog

def words : List String := ["תנו", "רבנן", "מנין", "שאומרים", "אבות", "שנאמר", "(תהלים", "כט,", "א)", "הבו", "לה'", "בני", "אלים", "ומנין", "שאומרים", "גבורות", "שנאמר", "הבו", "לה'", "כבוד", "ועוז", "ומנין", "שאומרים", "קדושות", "שנאמר", "הבו", "לה'", "כבוד", "שמו", "השתחוו", "לה'", "בהדרת", "קדש"]

abbrev blessings2474 : List String := ["patriarchs","might","holiness"]

theorem textualCase  :
    ((words.drop 2).take 4 = ["מנין", "שאומרים", "אבות", "שנאמר"]) ∧
    (blessings2474.head? = some "patriarchs") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["ומנין", "שאומרים", "קדושות"]) ∧
    (blessings2474.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PatriarchsMightAndHoliness
