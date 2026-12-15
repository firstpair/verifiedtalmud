import VerifiedTalmud.Catalog
/-! 12b:4. The flags mark that the alleyway is not open at both ends and that its residents made an eiruv. The baraita makes the thrower liable whether or not they made an eiruv. Same flags. Liability follows the alleyway being closed. -/
namespace Talmud.ThrowingIntoClosedCourtyards
open Catalog

def words : List String := ["והתניא", "חצירות", "של", "רבים", "ומבואות", "שאינן", "מפולשין", "בין", "עירבו", "ובין", "לא", "עירבו", "הזורק", "לתוכן", "חייב"]

abbrev liable (notThrough eiruv : Bool) : Bool := notThrough

theorem textualCase (e : Bool) :
    ((words.drop 7).take 5 = ["בין", "עירבו", "ובין", "לא", "עירבו"]) ∧
    (liable true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n e : Bool) :
    ((words.drop 12).take 3 = ["הזורק", "לתוכן", "חייב"]) ∧
    (liable n e = true → n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.ThrowingIntoClosedCourtyards
