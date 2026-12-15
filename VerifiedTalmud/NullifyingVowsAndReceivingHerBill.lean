import VerifiedTalmud.Catalog
/-! 47a:6–7. The first flag marks that she is in her youth, the second that she is in her father’s house. “Being in her youth, in her father’s house” gives the father nullification of her vows. “She departs and becomes” compares leaving a marriage to entering one; the father who receives her betrothal also receives her bill of divorce. -/
namespace Talmud.NullifyingVowsAndReceivingHerBill
open Catalog

def paragraph6 : List String := ["בהפרת", "נדריה:", "מנלן", "דכתיב", "(במדבר", "ל,", "יז)", "בנעוריה", "בית", "אביה:"]
def paragraph7 : List String := ["ומקבל", "את", "גיטה:", "מנלן", "דכתיב", "(דברים", "כד,", "ב)", "ויצאה", "והיתה", "איתקוש", "יציאה", "להוייה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev fatherNullifies (youth inFathersHouse : Bool) : Bool := youth && inFathersHouse
abbrev receivesBill (receivesBetrothal : Bool) : Bool := receivesBetrothal

theorem textualCase (h : Bool) :
    ((words.drop 3).take 6 = ["דכתיב", "(במדבר", "ל,", "יז)", "בנעוריה", "בית"]) ∧
    (fatherNullifies true true = true ∧ fatherNullifies false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 18).take 4 = ["ויצאה", "והיתה", "איתקוש", "יציאה"]) ∧
    (receivesBill true = true ∧ receivesBill false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NullifyingVowsAndReceivingHerBill
