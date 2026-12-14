import VerifiedTalmud.Catalog
/-! 78a:24–25. Measure the distance of the bill from each party in the same units. Exactly the three comparisons are possible. Take the debt as twice a half share. After one half is assigned the other half remains. -/
namespace Talmud.ThrownBillDistances
open Catalog

def paragraph24 : List String := ["מתני׳", "היתה", "עומדת", "ברשות", "הרבים", "וזרקו", "לה", "קרוב", "לה", "מגורשת", "קרוב", "לו", "אינה", "מגורשת", "מחצה", "על", "מחצה", "מגורשת", "ואינה", "מגורשת", "וכן", "לענין", "קדושין"]
def paragraph25 : List String := ["וכן", "לענין", "החוב", "אמר", "לו", "בעל", "חובו", "זרוק", "לי", "חובי", "וזרקו", "לו", "קרוב", "למלוה", "זכה", "המלוה", "קרוב", "ללוה", "הלוה", "חייב", "מחצה", "על", "מחצה", "שניהם", "יחלוקו:"]

def words : List String := paragraph24 ++ paragraph25


theorem textualCase (dw dh : Nat) :
    ((words.drop 7).take 13 = ["קרוב", "לה", "מגורשת", "קרוב", "לו", "אינה", "מגורשת", "מחצה", "על", "מחצה", "מגורשת", "ואינה", "מגורשת"]) ∧
    (dw < dh ∨ dh < dw ∨ dw = dh) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d h : Nat) :
    ((words.drop 43).take 5 = ["מחצה", "על", "מחצה", "שניהם", "יחלוקו:"]) ∧
    (d = 2*h → d - h = h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThrownBillDistances
