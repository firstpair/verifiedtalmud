import VerifiedTalmud.Catalog
/-! 46a:3–4. The first flag marks a monetary fine, the second lashes. The baraita reads the fine as money and the chastising as lashes; the defamer receives both. The flag marks a husband found to have defamed his bride. The verse fixes the fine at a hundred shekels of silver, given to the father of the young woman. -/
namespace Talmud.FineAndLashesForTheDefamer
open Catalog

def paragraph3 : List String := ["ת\"ר", "(דברים", "כב,", "יט)", "וענשו", "אותו", "זה", "ממון", "(דברים", "כב,", "יח)", "ויסרו", "זה", "מלקות"]
def paragraph4 : List String := ["בשלמא", "וענשו", "זה", "ממון", "דכתיב", "וענשו", "אותו", "מאה", "כסף", "ונתנו", "לאבי", "הנערה", "אלא", "ויסרו", "זה", "מלקות", "מנלן"]

def words : List String := paragraph3 ++ paragraph4
abbrev penalties (fined lashed : Bool) : Bool := fined && lashed
abbrev fineOf (defamed : Bool) : Nat := if defamed then 100 else 0

theorem textualCase (l : Bool) :
    ((words.drop 4).take 4 = ["וענשו", "אותו", "זה", "ממון"]) ∧
    (penalties true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 19).take 7 = ["וענשו", "אותו", "מאה", "כסף", "ונתנו", "לאבי", "הנערה"]) ∧
    (fineOf true = 100 ∧ fineOf false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineAndLashesForTheDefamer
