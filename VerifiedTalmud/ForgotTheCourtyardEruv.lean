import VerifiedTalmud.Catalog
/-! 69b:10–11. He is permitted and they are forbidden. The first flag is that he holds the rights; the second that he alone holds them. They forbid each other, since the rights are shared and neither holds them alone. -/
namespace Talmud.ForgotTheCourtyardEruv
open Catalog

def paragraph10 : List String := ["מתני׳", "אנשי", "חצר", "ששכח", "אחד", "מהן", "ולא", "עירב", "ביתו", "אסור", "מלהכניס", "ומלהוציא", "לו", "ולהם", "ושלהם", "מותרין", "לו", "ולהם", "נתנו", "לו", "רשותן", "הוא", "מותר", "והן", "אסורין"]
def paragraph11 : List String := ["היו", "שנים", "אוסרין", "זה", "על", "זה", "שאחד", "נותן", "רשות", "ונוטל", "רשות", "שנים", "נותנין", "רשות", "ואין", "נוטלין", "רשות"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayCarry (hasRights alone : Bool) := hasRights && alone

theorem textualCase (a : Bool) :
    ((words.drop 18).take 7 = ["נתנו", "לו", "רשותן", "הוא", "מותר", "והן", "אסורין"]) ∧
    (mayCarry true true = true ∧ mayCarry false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    ((words.drop 25).take 6 = ["היו", "שנים", "אוסרין", "זה", "על", "זה"]) ∧
    (mayCarry true false = false ∧ mayCarry h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ForgotTheCourtyardEruv
