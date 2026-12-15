import VerifiedTalmud.Catalog
/-! 139b:4–5. Hold purchaser treatment of the husband fixed and vary whether other purchasers lose. Test the force of the objection while retaining both the economic loss and the husband’s classification. -/
namespace Talmud.LossAssumedByThePurchasers
open Catalog

def paragraph4 : List String := ["והא", "גבי", "דר'", "יוסי", "בר'", "חנינא", "דאיכא", "פסידא", "ללקוחות", "ושויוהו", "רבנן", "כלוקח"]
def paragraph5 : List String := ["התם", "אינהו", "אפסידו", "אנפשייהו", "כיון", "דאיכא", "בעל", "לא", "איבעי", "להו", "למיזבן", "מאיתתא", "דיתבא", "תותי", "גברא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev objection (loss purchaser : Bool) := loss && purchaser
abbrev unanswered (loss purchaser assumed : Bool) := objection loss purchaser && !assumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 6 = ["דאיכא", "פסידא", "ללקוחות", "ושויוהו", "רבנן", "כלוקח"]) ∧
    (objection l true ≠ objection l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 4 = ["התם", "אינהו", "אפסידו", "אנפשייהו"] ∧
     (words.drop 19).take 8 = ["לא", "איבעי", "להו", "למיזבן", "מאיתתא", "דיתבא", "תותי", "גברא:"]) ∧
    (unanswered true true a ≠ objection true true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LossAssumedByThePurchasers
