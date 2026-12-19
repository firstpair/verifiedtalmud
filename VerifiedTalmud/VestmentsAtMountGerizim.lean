import VerifiedTalmud.Catalog
/-! 27b:5–8. For consecrated vestments without an exception, location controls. Inside the Temple the baraita permits use even outside service. Keep both answers open. The clothes could merely have been fit for use as vestments, or an exceptional need could have justified the departure. -/
namespace Talmud.VestmentsAtMountGerizim
open Catalog

def paragraph5 : List String := ["ת\"ש", "בגדי", "כהונה", "היוצא", "בהן", "למדינה", "אסור", "במקדש", "בין", "בשעת", "עבודה", "ובין", "שלא", "בשעת", "עבודה", "מותר", "מפני", "שבגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "ש\"מ"]
def paragraph6 : List String := ["ובמדינה", "לא", "והתניא", "בכ\"א", "בו", "יום", "הר", "גריזים", "דלא", "למיספד", "כדאיתא", "ביומא", "פרק", "בא", "לו", "כ\"ג", "קרוב", "וכו'"]
def paragraph7 : List String := ["עד", "איבעית", "אימא", "ראויין", "הן", "לבגדי", "כהונה"]
def paragraph8 : List String := ["ואי", "בעית", "אימא", "(תהלים", "קיט,", "קכו)", "עת", "לעשות", "לה'", "הפרו", "תורתך:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def consistent (insideTemple consecrated exceptionalNeed : Bool) :=
  insideTemple || !consecrated || exceptionalNeed

theorem textualCase (inside : Bool) :
    ((words.drop 1).take 6 = ["בגדי", "כהונה", "היוצא", "בהן", "למדינה", "אסור"] ∧
     (words.drop 7).take 9 = ["במקדש", "בין", "בשעת", "עבודה", "ובין", "שלא", "בשעת", "עבודה", "מותר"] ∧
     (words.drop 23).take 2 = ["ובמדינה", "לא"]) ∧
    (consistent inside true false = true ↔ inside = true) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

theorem consequence (holy urgent : Bool) :
    ((words.drop 28).take 3 = ["יום", "הר", "גריזים"] ∧
     (words.drop 44).take 4 = ["ראויין", "הן", "לבגדי", "כהונה"] ∧
     (words.drop 54).take 5 = ["עת", "לעשות", "לה'", "הפרו", "תורתך:"]) ∧
    (consistent false holy urgent = true ↔ holy = false ∨ urgent = true) := by
  refine ⟨by decide, ?_⟩
  cases holy <;> cases urgent <;> decide

end Talmud.VestmentsAtMountGerizim
