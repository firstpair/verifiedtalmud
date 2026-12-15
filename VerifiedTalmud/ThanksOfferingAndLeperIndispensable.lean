import VerifiedTalmud.Catalog
/-! 19a:13–14. The first flag marks “statute” written of the offering, the second its comparison to the nazirite’s offering. The thanks offering is compared to the nazirite’s, so its items are indispensable. The first flag marks “statute”. “This shall be the law of the leper” counts as if statute were written. -/
namespace Talmud.ThanksOfferingAndLeperIndispensable
open Catalog

def paragraph13 : List String := ["הרי", "תודה", "דלא", "כתיבא", "ביה", "אלא", "תורה", "ותנן", "ארבעה", "שבתודה", "מעכבין", "זה", "את", "זה", "שאני", "תודה", "דאיתקש", "לנזיר", "דכתיב", "(ויקרא", "ז,", "יג)", "על", "זבח", "תודת", "שלמיו", "ואמר", "מר", "שלמיו", "לרבות", "שלמי", "נזיר"]
def paragraph14 : List String := ["והרי", "מצורע", "דלא", "כתיב", "ביה", "אלא", "תורה", "ותנן", "ארבעה", "מינין", "שבמצורע", "מעכבין", "זה", "את", "זה", "שאני", "התם", "כיון", "דכתיב", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "כמאן", "דכתיב", "ביה", "חוקה", "דמי"]

def words : List String := paragraph13 ++ paragraph14
abbrev indispensable (statuteWritten comparedToNazirite : Bool) : Bool := statuteWritten || comparedToNazirite

theorem textualCase (s : Bool) :
    ((words.drop 7).take 7 = ["ותנן", "ארבעה", "שבתודה", "מעכבין", "זה", "את", "זה"]) ∧
    (indispensable s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    ((words.drop 54).take 4 = ["זאת", "תהיה", "תורת", "המצורע"]) ∧
    (indispensable true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThanksOfferingAndLeperIndispensable
