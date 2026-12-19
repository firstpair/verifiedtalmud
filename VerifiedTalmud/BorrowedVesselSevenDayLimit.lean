import VerifiedTalmud.Catalog
/-! 22b:7–8. Assume the other conditions for purification. For the first concern the borrowers can immerse the vessel themselves. Starting the process during the loan requires sprinkling on days three and seven. A loan shorter than seven days fails even granting all actions. -/
namespace Talmud.BorrowedVesselSevenDayLimit
open Catalog

def paragraph7 : List String := ["קתני", "מיהת", "לך", "ולו", "אלמא", "שאלינן", "מינייהו", "כי", "שיילינן", "מינייהו", "מטבלינן", "להו"]
def paragraph8 : List String := ["אי", "הכי", "ניהדרו", "להו", "ב\"ה", "לב\"ש", "כי", "שאלינן", "מינייהו", "מטבלינן", "להו", "טמא", "מת", "בעי", "הזאה", "ג'", "וז'", "ומנא", "לז'", "יומי", "לא", "מושלי", "אינשי"]

def words : List String := paragraph7 ++ paragraph8
def ready (corpse immersed dayThree daySeven : Bool) (loan : Nat) :=
  immersed && (!corpse || (dayThree && daySeven && decide (7 ≤ loan)))

theorem textualCase (immersed : Bool) :
    ((words.drop 4).take 3 = ["אלמא", "שאלינן", "מינייהו"] ∧
     (words.drop 7).take 5 = ["כי", "שיילינן", "מינייהו", "מטבלינן", "להו"]) ∧
    (ready false immersed false false 1 = immersed) := by
  refine ⟨by decide, ?_⟩
  cases immersed <;> decide

theorem consequence (n : Nat) (h : n < 7) :
    ((words.drop 23).take 6 = ["טמא", "מת", "בעי", "הזאה", "ג'", "וז'"] ∧
     (words.drop 29).take 6 = ["ומנא", "לז'", "יומי", "לא", "מושלי", "אינשי"]) ∧
    (ready true true true true n = false) := by
  refine ⟨by decide, ?_⟩
  simp [ready, Nat.not_le.mpr h]

end Talmud.BorrowedVesselSevenDayLimit
