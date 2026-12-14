import VerifiedTalmud.Catalog
/-! 48a:6. The first flag reads the document as a note of a debt owed by others, the second as betrothal with a loan. On the first reading Rabbi Meir would contradict his own ruling. The document is the woman’s own promissory note, and the dispute is about betrothal with a loan. -/
namespace Talmud.WhoseDocumentInTheBetrothal
open Catalog

def words : List String := ["האי", "שטר", "ה\"ד", "אילימא", "שט\"ח", "דאחרים", "קשיא", "דר\"מ", "אדר\"מ", "אלא", "בשט\"ח", "דידה", "ובמקדש", "במלוה", "קא", "מיפלגי"]

abbrev tenable (othersNote loanBetrothal : Bool) : Bool := !othersNote && loanBetrothal

theorem textualCase (l : Bool) :
    ((words.drop 5).take 2 = ["דאחרים", "קשיא"]) ∧
    (tenable true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 11).take 5 = ["דידה", "ובמקדש", "במלוה", "קא", "מיפלגי"]) ∧
    (tenable false true = true ∧ tenable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WhoseDocumentInTheBetrothal
