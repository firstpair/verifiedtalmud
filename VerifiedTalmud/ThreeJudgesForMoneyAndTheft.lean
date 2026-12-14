import VerifiedTalmud.Catalog
/-! 2a:1. The flags say the case is a monetary case, robbery, personal injury, damage (full or half), or a multiple payment (double, four or five times). The mishna assigns each of these categories to a court of three; the first flag alone suffices. The last flag says the claim is for a multiple payment of a thief, double or four or five times the principal; the mishna lists these too among the cases of three, whatever the other flags say. -/
namespace Talmud.ThreeJudgesForMoneyAndTheft
open Catalog

def words : List String := ["מתני׳", "דיני", "ממונות", "בשלשה", "גזילות", "וחבלות", "בשלשה", "נזק", "וחצי", "נזק", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "בשלשה"]

abbrev threeJudgeCase (monetary robbery injury damage multiplePayment : Bool) : Bool := monetary || robbery || injury || damage || multiplePayment

theorem textualCase (r i d p : Bool) :
    ((words.drop 1).take 3 = ["דיני", "ממונות", "בשלשה"]) ∧
    (threeJudgeCase true r i d p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> cases d <;> cases p <;> decide

theorem consequence (m r i d : Bool) :
    ((words.drop 10).take 6 = ["תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "בשלשה"]) ∧
    (threeJudgeCase m r i d true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> cases i <;> cases d <;> decide

end Talmud.ThreeJudgesForMoneyAndTheft
