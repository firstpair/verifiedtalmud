import VerifiedTalmud.Catalog
/-! 39a:18–19. The first flag marks the eldest brother, the second that the other brothers refused. The duty is first the eldest’s; if he refuses they ask each brother, and if all refuse they return to the eldest and tell him to perform either ḥalitza or levirate marriage. They do not listen to one who defers to a minor or an absent brother, but tell him to perform ḥalitza or levirate marriage now. -/
namespace Talmud.TheEldestBrotherAndTheLevirateDuty
open Catalog

def paragraph18 : List String := ["מתני׳", "מצוה", "בגדול", "לייבם", "לא", "רצה", "מהלכין", "על", "כל", "האחין", "לא", "רצו", "חוזרין", "אצל", "גדול", "ואומרים", "לו", "עליך", "מצוה", "או", "חלוץ", "או", "ייבם"]
def paragraph19 : List String := ["תלה", "בקטן", "עד", "שיגדיל", "או", "בגדול", "עד", "שיבא", "ממדינת", "הים", "או", "חרש", "או", "שוטה", "אין", "שומעין", "לו", "אלא", "אומרים", "לו", "עליך", "מצוה", "או", "חלוץ", "או", "ייבם:"]

def words : List String := paragraph18 ++ paragraph19
abbrev compelled (eldest othersRefused : Bool) : Bool := eldest && othersRefused
abbrev waitAllowed (forMinorOrAbsent : Bool) : Bool := !forMinorOrAbsent

theorem textualCase (r : Bool) :
    ((words.drop 10).take 5 = ["לא", "רצו", "חוזרין", "אצל", "גדול"]) ∧
    (compelled true true = true ∧ compelled false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 23).take 10 = ["תלה", "בקטן", "עד", "שיגדיל", "או", "בגדול", "עד", "שיבא", "ממדינת", "הים"]) ∧
    (waitAllowed true = false ∧ waitAllowed false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheEldestBrotherAndTheLevirateDuty
