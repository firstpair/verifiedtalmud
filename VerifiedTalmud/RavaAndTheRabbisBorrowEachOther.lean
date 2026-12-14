import VerifiedTalmud.Catalog
/-! 97a:9–10. Rava says rather they borrowed him, while he was in their service; a borrower whose owner is in his service is exempt. On the days of the kalla gathering Rava borrows them; on other days they borrow him. -/
namespace Talmud.RavaAndTheRabbisBorrowEachOther
open Catalog

def paragraph9 : List String := ["אמרו", "ליה", "רבנן", "לרבא", "שאיל", "לן", "מר", "אקפיד", "אמר", "להו", "לאפקועי", "ממונאי", "קא", "בעיתו", "אדרבה", "אתון", "שאילתון", "לי", "דאילו", "אנא", "מצי", "אישתמוטי", "לכו", "ממסכתא", "למסכתא", "אתון", "לא", "מציתו", "לאישתמוטי"]
def paragraph10 : List String := ["ולא", "היא", "איהו", "שאיל", "להו", "ביומא", "דכלה", "אינהו", "שאילו", "ליה", "בשאר", "יומי"]

def words : List String := paragraph9 ++ paragraph10
abbrev exemptBorrower (ownerInService borrowed : Bool) := ownerInService && borrowed
abbrev ravaIsBorrower (kallaDay otherDays : Bool) := kallaDay && !otherDays

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["אדרבה", "אתון", "שאילתון", "לי"]) ∧
    (exemptBorrower true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 10 = ["איהו", "שאיל", "להו", "ביומא", "דכלה", "אינהו", "שאילו", "ליה", "בשאר", "יומי"]) ∧
    (ravaIsBorrower true false = true ∧ ravaIsBorrower false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaAndTheRabbisBorrowEachOther
