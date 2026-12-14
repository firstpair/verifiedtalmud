import VerifiedTalmud.Catalog
/-! 84b:1–2. Both are forbidden until they make an eiruv; the first flag marks residents of the lower balcony drawing through the upper one. The lower residents climb to the upper balcony to draw water, so they forbid it; the catalog has two entries for Rav Adda bar Ahava, so he is left unnamed. -/
namespace Talmud.LowerBalconyDrawsThroughTheUpper
open Catalog

def paragraph1 : List String := ["תא", "שמע", "שתי", "גזוזטראות", "זו", "למעלה", "מזו", "עשו", "לעליונה", "ולא", "עשו", "לתחתונה", "שתיהן", "אסורות", "עד", "שיערבו"]
def paragraph2 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "בבאין", "בני", "תחתונה", "דרך", "עליונה", "למלאות"]

def words : List String := paragraph1 ++ paragraph2
abbrev upperForbidden (lowerPassesThrough upperPartitioned : Bool) : Bool := lowerPassesThrough

theorem textualCase (p : Bool) :
    ((words.drop 7).take 7 = ["עשו", "לעליונה", "ולא", "עשו", "לתחתונה", "שתיהן", "אסורות"]) ∧
    (upperForbidden true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    ((words.drop 21).take 6 = ["בבאין", "בני", "תחתונה", "דרך", "עליונה", "למלאות"]) ∧
    (upperForbidden l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LowerBalconyDrawsThroughTheUpper
