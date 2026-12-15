import VerifiedTalmud.Catalog
/-! 49a:18–19. Use a common unit for the measured amount and the intended handful. This reading determines quantity. Compare a repeated scoop with the proposed use of a measure yielding the same amount. Both are consistent with equality alone. -/
namespace Talmud.ScoopMeasureAndRepetition
open Catalog

def paragraph18 : List String := ["דאיבעיא", "להו", "חופן", "חוזר", "וחופן", "או", "לא", "תא", "שמע", "כך", "היתה", "מידתה", "מאי", "לאו", "כשם", "שמדתה", "מבחוץ", "כך", "מדתה", "מבפנים"]
def paragraph19 : List String := ["לא", "דילמא", "שאם", "רצה", "לעשות", "מדה", "עושה", "אי", "נמי", "שלא", "יחסר", "ושלא", "יותיר"]

def words : List String := paragraph18 ++ paragraph19
abbrev precise (outside inside : Nat) := outside ≤ inside ∧ inside ≤ outside
abbrev account (repeatAct : Bool) (outside inside : Nat) := precise outside inside ∧ (repeatAct = true ∨ outside = inside)

theorem textualCase (a b : Nat) :
    ((words.drop 22).take 5 = ["שאם", "רצה", "לעשות", "מדה", "עושה"] ∧
     (words.drop 29).take 4 = ["שלא", "יחסר", "ושלא", "יותיר"]) ∧
    (precise a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold precise
  omega

theorem consequence (n : Nat) :
    ((words.drop 2).take 5 = ["חופן", "חוזר", "וחופן", "או", "לא"] ∧
     (words.drop 14).take 6 = ["כשם", "שמדתה", "מבחוץ", "כך", "מדתה", "מבפנים"]) ∧
    (account true n n ∧ account false n n) := by
  refine ⟨by decide, ?_⟩
  simp [account,precise]

end Talmud.ScoopMeasureAndRepetition
