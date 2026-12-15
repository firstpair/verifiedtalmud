import VerifiedTalmud.Catalog
/-! 20b:1–2. The initial account places the bed’s weave over its exterior. The question asks why the covered surface would require polishing. Both are woven inside. Holes in the bed frame contrast with loops in the dargash. -/
namespace Talmud.WeavingInsideTheBedFrame
open Catalog

def paragraph1 : List String := ["סירוגו", "מתוכו", "מטה", "סירוגה", "מעל", "גבה"]
def paragraph2 : List String := ["מיתיבי", "כלי", "עץ", "מאימתי", "מקבלין", "טומאה", "המטה", "והעריסה", "משישופם", "בעור", "הדג", "ואי", "מטה", "מסורגת", "(היא)", "מעל", "גבה", "למה", "לי", "שיפת", "עור", "הדג", "אלא", "הא", "והא", "מתוכו", "מטה", "אעולי", "ואפוקי", "בבזיוני", "דרגש", "אעולי", "ואפוקי", "באבקתא"]

def words : List String := paragraph1 ++ paragraph2
inductive Frame where | bed | dargash deriving DecidableEq
open Frame
abbrev inside (revised : Bool) (f : Frame) := revised || decide (f = dargash)
abbrev holes (f : Frame) := f = bed

theorem textualCase  :
    ((words.drop 0).take 6 = ["סירוגו", "מתוכו", "מטה", "סירוגה", "מעל", "גבה"] ∧
     (words.drop 17).take 11 = ["ואי", "מטה", "מסורגת", "(היא)", "מעל", "גבה", "למה", "לי", "שיפת", "עור", "הדג"]) ∧
    (inside false dargash = true ∧ inside false bed = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Frame) :
    ((words.drop 28).take 4 = ["אלא", "הא", "והא", "מתוכו"] ∧
     (words.drop 32).take 8 = ["מטה", "אעולי", "ואפוקי", "בבזיוני", "דרגש", "אעולי", "ואפוקי", "באבקתא"]) ∧
    (inside true f = true ∧ (¬ holes f ↔ f = dargash)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WeavingInsideTheBedFrame
