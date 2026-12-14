import VerifiedTalmud.Catalog
/-! 17b:15–16. He is forbidden to her mother, so he holds a levirate bond exists; the flags mark the bond and her waiting. One might have said the bond applies only with one brother, not with two; the model shows that reading. -/
namespace Talmud.LevirateBondAndHerMother
open Catalog

def paragraph15 : List String := ["ורב", "יהודה", "אמר", "שומרת", "יבם", "שמתה", "אסור", "באמה", "אלמא", "קסבר", "יש", "זיקה", "ולימא", "הלכה", "כדברי", "האומר", "יש", "זיקה"]
def paragraph16 : List String := ["אי", "הוה", "אמר", "הכי", "הוה", "אמינא", "הנ\"מ", "בחד", "אבל", "בתרי", "אין", "זיקה", "והא", "כי", "פליגי", "בתרי", "פליגי", "אלא", "אי", "אמר", "הכי"]

def words : List String := paragraph15 ++ paragraph16
abbrev motherForbidden (bond waiting : Bool) : Bool := bond && waiting
abbrev bondExists (brothers : Nat) (oneOnly : Bool) : Bool := !oneOnly || brothers == 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["ורב", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["שומרת", "יבם", "שמתה", "אסור", "באמה"]) ∧
    (motherForbidden b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 6 = ["הנ\"מ", "בחד", "אבל", "בתרי", "אין", "זיקה"]) ∧
    (bondExists 1 true = true ∧ bondExists 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateBondAndHerMother
