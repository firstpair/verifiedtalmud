import VerifiedTalmud.Catalog
/-! 86b:15–17. There were three courts: at the entrance of the Temple Mount, at the entrance of the Courtyard, and in the Chamber of Hewn Stone. The first flag is that the court at the Temple Mount had heard a tradition; the second that the court at the Courtyard had. If the court at the Temple Mount has heard, it tells them; if not, they go on to the court at the entrance of the Courtyard, and from there to the Chamber of Hewn Stone. -/
namespace Talmud.ThreeCourtsForTheRebelliousElder
open Catalog

def paragraph15 : List String := ["מתני׳", "זקן", "ממרא", "על", "פי", "ב\"ד", "שנאמר", "(דברים", "יז,", "ח)", "כי", "יפלא", "ממך", "דבר", "למשפט", "שלשה", "בתי", "דינין", "היו", "שם", "אחד", "יושב", "על", "פתח", "הר", "הבית", "ואחד", "יושב", "על", "פתח", "העזרה", "ואחד", "יושב", "בלשכת", "הגזית"]
def paragraph16 : List String := ["באין", "לזה", "שעל", "פתח", "הר", "הבית", "ואומר", "כך", "דרשתי", "וכך", "דרשו", "חבירי", "כך", "לימדתי", "וכך", "לימדו", "חבירי", "אם", "שמעו", "אמר", "להם"]
def paragraph17 : List String := ["ואם", "לאו", "באין", "להן", "לאותן", "שעל", "פתח", "עזרה", "ואומר", "כך", "דרשתי", "וכך", "דרשו", "חבירי", "כך", "לימדתי", "וכך", "לימדו", "חבירי", "אם", "שמעו", "אמר", "להם"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev courtsVisited (heardAtMount heardAtCourtyard : Bool) : Nat := if heardAtMount then 1 else if heardAtCourtyard then 2 else 3

theorem textualCase (a b : Bool) :
    ((words.drop 15).take 5 = ["שלשה", "בתי", "דינין", "היו", "שם"]) ∧
    (courtsVisited a b ≤ 3) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 56).take 8 = ["ואם", "לאו", "באין", "להן", "לאותן", "שעל", "פתח", "עזרה"]) ∧
    (courtsVisited true s = 1 ∧ courtsVisited false true = 2 ∧ courtsVisited false false = 3) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeCourtsForTheRebelliousElder
