import VerifiedTalmud.Catalog
/-! 18b:10. The challenge contrasts ordinary betrothal with designation initiated by the master. In this argument the latter allows a later sale before completed marriage. The question concludes on 19a. Completed marriage removes the father’s authority on either route. -/
namespace Talmud.TheLimitOfTheDesignationAnalogy
open Catalog

def words : List String := ["האי", "מאי", "בשלמא", "אירוסין", "מאירוסין", "שאני", "אלא", "נישואין", "מנישואין"]

abbrev resale673 (designation married : Bool) := designation && !married

theorem textualCase (m : Bool) :
    ((words.drop 2).take 4 = ["בשלמא", "אירוסין", "מאירוסין", "שאני"]) ∧
    (resale673 true m ≠ resale673 false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 6).take 3 = ["אלא", "נישואין", "מנישואין"]) ∧
    (resale673 d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheLimitOfTheDesignationAnalogy
