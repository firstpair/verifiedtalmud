import VerifiedTalmud.Catalog
/-! 76a:7–8. The numbers are the window’s side and its height above the ground in handbreadths. A window less than four by four, or above ten handbreadths, is no opening, so each must make its own eruv. -/
namespace Talmud.WindowBetweenTwoCourtyards
open Catalog

def paragraph7 : List String := ["מתני׳", "חלון", "שבין", "ב'", "חצירות", "ד'", "על", "ד'", "בתוך", "עשרה", "מערבין", "שנים", "ואם", "רצו", "מערבין", "א'"]
def paragraph8 : List String := ["פחות", "מד'", "על", "ד'", "או", "למעלה", "מי'", "מערבין", "שנים", "ואין", "מערבין", "אחד:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayJoin (side height : Nat) : Prop := 4 ≤ side ∧ height ≤ 10

theorem textualCase (s h : Nat) :
    ((words.drop 1).take 9 = ["חלון", "שבין", "ב'", "חצירות", "ד'", "על", "ד'", "בתוך", "עשרה"]) ∧
    (s = 4 → h = 6 → mayJoin s h) := by
  refine ⟨by decide, ?_⟩
  unfold mayJoin
  omega

theorem consequence (s h : Nat) :
    ((words.drop 16).take 7 = ["פחות", "מד'", "על", "ד'", "או", "למעלה", "מי'"]) ∧
    ((s = 3 → ¬ mayJoin s h) ∧ (h = 11 → ¬ mayJoin s h)) := by
  refine ⟨by decide, ?_⟩
  unfold mayJoin
  omega

end Talmud.WindowBetweenTwoCourtyards
