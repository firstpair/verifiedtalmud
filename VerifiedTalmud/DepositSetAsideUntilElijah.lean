import VerifiedTalmud.Catalog
/-! 3a:6–7. The first flag is Rabbi Yosei’s view, the second that one claimant is certainly a swindler. The whole sum is set aside until Elijah comes. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. Where the two may have picked up the garment together, no one is certainly lying, so nothing is set aside. -/
namespace Talmud.DepositSetAsideUntilElijah
open Catalog

def paragraph6 : List String := ["אלא", "אי", "אמרת", "ר'", "יוסי", "היא", "השתא", "ומה", "התם", "דבודאי", "איכא", "מנה", "למר", "ואיכא", "מנה", "למר", "אמר", "ר'", "יוסי", "יהא", "מונח", "עד", "שיבא", "אליהו", "הכא", "דאיכא", "למימר", "דחד", "מינייהו", "הוא", "לא", "כ\"ש"]
def paragraph7 : List String := ["אפי'", "תימא", "ר'", "יוסי", "התם", "ודאי", "איכא", "רמאי", "הכא", "מי", "יימר", "דאיכא", "רמאי", "אימא", "תרוייהו", "בהדי", "הדדי", "אגבהוה"]

def words : List String := paragraph6 ++ paragraph7
abbrev setAside (yoseView certainSwindler : Bool) : Bool := yoseView && certainSwindler

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  if p = «elijah» then decide ((words.drop 23).take 1 = ["אליהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 19).take 5 = ["יהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (setAside true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 40).take 5 = ["הכא", "מי", "יימר", "דאיכא", "רמאי"]) ∧
    (setAside y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.DepositSetAsideUntilElijah
