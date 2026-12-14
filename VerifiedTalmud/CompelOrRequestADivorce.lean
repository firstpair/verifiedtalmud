import VerifiedTalmud.Catalog
/-! 65a:14–15. Measure 0 is nothing, 1 a request, 2 compulsion. In the first clause there is neither; in the latter Rav compels and Shmuel requests. The first flag marks compulsion, the second that he wants to stay free to marry her relative. He may object that he does not want to be forbidden to her relatives. -/
namespace Talmud.CompelOrRequestADivorce
open Catalog

def paragraph14 : List String := ["איתמר", "רב", "אמר", "כופין", "ושמואל", "אמר", "מבקשין", "אהייא", "אילימא", "ארישא", "לאו", "כופין", "איכא", "ולא", "מבקשין", "איכא", "אלא", "אסיפא"]
def paragraph15 : List String := ["בשלמא", "מבקשין", "לחיי", "אלא", "כופין", "אמאי", "אמר", "לא", "ניחא", "לי", "דאיתסר", "בקריבה"]

def words : List String := paragraph14 ++ paragraph15
abbrev court (ravView latterClause : Bool) : Nat := if !latterClause then 0 else if ravView then 2 else 1
abbrev complaint (compelled wantsRelative : Bool) : Bool := compelled && wantsRelative

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["רב", "אמר", "כופין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["ושמואל", "אמר", "מבקשין"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["לאו", "כופין", "איכא", "ולא", "מבקשין", "איכא"]) ∧
    (court r false = 0 ∧ court true true = 2 ∧ court false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["אמר", "לא", "ניחא", "לי", "דאיתסר", "בקריבה"]) ∧
    (complaint true true = true ∧ (complaint c w = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.CompelOrRequestADivorce
