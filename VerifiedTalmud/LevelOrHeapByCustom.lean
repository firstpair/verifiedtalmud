import VerifiedTalmud.Catalog
/-! 89a:3–4. The first flag marks a place where the custom is to heap, the second that the seller heaps. A full and just measure (Deuteronomy 25:15) means measuring by the custom of the place. The first flag marks a deviation from the custom, the second a measure that matches it. Even with a lower or higher price, a deviating seller is not heeded. -/
namespace Talmud.LevelOrHeapByCustom
open Catalog

def paragraph3 : List String := ["ת\"ר", "מנין", "שאין", "מוחקין", "במקום", "שגודשין", "ואין", "גודשין", "במקום", "שמוחקין", "ת\"ל", "(דברים", "כה,", "טו)", "איפה", "שלמה"]
def paragraph4 : List String := ["ומנין", "שאם", "אמר", "הריני", "מוחק", "במקום", "שגודשין", "ולפחות", "לו", "מן", "הדמים", "והריני", "גודש", "במקום", "שמוחקין", "ולהוסיף", "לו", "על", "הדמים", "שאין", "שומעין", "לו", "ת\"ל", "(דברים", "כה,", "טו)", "איפה", "שלמה", "וצדק", "יהיה", "לך"]

def words : List String := paragraph3 ++ paragraph4
abbrev followsCustom (customHeap heaps : Bool) : Bool := customHeap == heaps
abbrev heeded (deviates matchesCustom : Bool) : Bool := !deviates || matchesCustom

theorem textualCase (c : Bool) :
    ((words.drop 2).take 4 = ["שאין", "מוחקין", "במקום", "שגודשין"]) ∧
    (followsCustom c c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 35).take 3 = ["שאין", "שומעין", "לו"]) ∧
    (heeded true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LevelOrHeapByCustom
