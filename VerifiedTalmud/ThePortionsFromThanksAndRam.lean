import VerifiedTalmud.Catalog
/-! 55a:9. For both offerings assume each application reaches two different sides and no side is counted twice. Within the day and following night, keep place and the midnight deadline fixed. The priestly household includes the listed wives, children and slaves. Assume other qualifications. -/
namespace Talmud.ThePortionsFromThanksAndRam
open Catalog

def words : List String := ["מתני׳", "התודה", "ואיל", "נזיר", "קדשים", "קלים", "שחיטתן", "בכל", "מקום", "בעזרה", "ודמן", "טעון", "שתי", "מתנות", "שהן", "ארבע", "ונאכלין", "בכל", "העיר", "לכל", "אדם", "בכל", "מאכל", "ליום", "ולילה", "עד", "חצות", "המורם", "מהם", "כיוצא", "בהן", "אלא", "שהמורם", "נאכל", "לכהנים", "לנשיהם", "ולבניהם", "ולעבדיהם:"]

def atCorners (applications : Nat) := 2 * applications
def mayEat (inCity beforeMidnight priestHouse raised : Bool) :=
  inCity && beforeMidnight && (!raised || priestHouse)

theorem textualCase (n : Nat) :
    ((words.drop 1).take 9 = ["התודה", "ואיל", "נזיר", "קדשים", "קלים", "שחיטתן", "בכל", "מקום", "בעזרה"] ∧
     (words.drop 10).take 6 = ["ודמן", "טעון", "שתי", "מתנות", "שהן", "ארבע"]) ∧
    (atCorners n = 4 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold atCorners
  omega

theorem consequence (city timely house : Bool) :
    ((words.drop 16).take 11 = ["ונאכלין", "בכל", "העיר", "לכל", "אדם", "בכל", "מאכל", "ליום", "ולילה", "עד", "חצות"] ∧
     (words.drop 32).take 6 = ["שהמורם", "נאכל", "לכהנים", "לנשיהם", "ולבניהם", "ולעבדיהם:"]) ∧
    (mayEat city timely house false ≠ mayEat city timely house true ↔ city = true ∧ timely = true ∧ house = false) := by
  refine ⟨by decide, ?_⟩
  cases city <;> cases timely <;> cases house <;> decide

end Talmud.ThePortionsFromThanksAndRam
