import VerifiedTalmud.Catalog
/-! 29a:1–4. Count half-olive units. Mixed intentions reach the disqualification threshold but fail the exclusive time condition. Hold all other conditions fixed and admit only the two improper intentions in the text. The additional consequence requires exclusively late consumption intent. -/
namespace Talmud.CombinedIntentAndTheSinglePenalty
open Catalog

def paragraph1 : List String := ["לא", "יערב", "בו", "מחשבות", "אחרות"]
def paragraph2 : List String := ["פיגול", "זה", "חוץ", "למקומו"]
def paragraph3 : List String := ["יהיה", "מלמד", "שמצטרפין", "זה", "עם", "זה"]
def paragraph4 : List String := ["והנפש", "האוכלת", "ממנו", "אחד", "ולא", "שנים", "ואיזה", "זה", "חוץ", "לזמנו", "דגמר", "עון", "עון", "מנותר", "דדמי", "ליה", "בז\"ב"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev invalid (late away : Nat) := 2 ≤ late + away
abbrev special (late away : Nat) := 2 ≤ late ∧ away = 0

theorem textualCase  :
    ((words.drop 0).take 5 = ["לא", "יערב", "בו", "מחשבות", "אחרות"] ∧
     (words.drop 5).take 4 = ["פיגול", "זה", "חוץ", "למקומו"] ∧
     (words.drop 9).take 6 = ["יהיה", "מלמד", "שמצטרפין", "זה", "עם", "זה"]) ∧
    (invalid 1 1 ∧ ¬ special 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t p : Nat) :
    ((words.drop 15).take 10 = ["והנפש", "האוכלת", "ממנו", "אחד", "ולא", "שנים", "ואיזה", "זה", "חוץ", "לזמנו"]) ∧
    (invalid t p → (¬ special t p ↔ 0 < p)) := by
  refine ⟨by decide, ?_⟩
  unfold invalid special
  omega

end Talmud.CombinedIntentAndTheSinglePenalty
