import VerifiedTalmud.Catalog
/-! 39a:21–23. The first flag says the eldest refuses both ḥalitza and levirate marriage, the second that levirate marriage by a younger brother is preferable to ḥalitza by the eldest. If he offered ḥalitza and the court still turned to the brothers, that could only be because a younger brother’s levirate marriage is preferable. The Gemara answers that the mishna may speak of an eldest who refuses both; then the court turns to the brothers whichever view is right, so the mishna proves nothing. -/
namespace Talmud.EldestRefusingBothHalitzaAndLevirate
open Catalog

def paragraph21 : List String := ["מאן", "דאמר", "ביאת", "קטן", "עדיפא", "דהא", "מצוה", "בייבום", "ומאן", "דאמר", "חליצת", "גדול", "עדיפא", "במקום", "גדול", "ביאת", "קטן", "לאו", "כלום", "היא"]
def paragraph22 : List String := ["תנן", "לא", "רצה", "מחזירין", "על", "כל", "האחין", "מאי", "לאו", "לא", "רצה", "לייבם", "אלא", "לחלוץ", "וקתני", "מהלכין", "אצל", "האחין", "שמע", "מינה", "ביאת", "קטן", "עדיפא"]
def paragraph23 : List String := ["לא", "לא", "רצה", "לחלוץ", "ולא", "לייבם", "דכוותה", "גבי", "האחין", "לא", "רצו", "לא", "לחלוץ", "ולא", "לייבם", "אמאי", "חוזרים", "אצל", "הגדול", "למיכפייה", "לכפייה", "לדידהו", "כיון", "דמצוה", "עליה", "דידיה", "רמיא", "לדידיה", "כייפינן"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev courtTurnsToBrothers (refusesBoth minorLevirateBetter : Bool) : Bool := refusesBoth || minorLevirateBetter

theorem textualCase (b : Bool) :
    ((words.drop 38).take 5 = ["שמע", "מינה", "ביאת", "קטן", "עדיפא"]) ∧
    (courtTurnsToBrothers false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 43).take 6 = ["לא", "לא", "רצה", "לחלוץ", "ולא", "לייבם"]) ∧
    (courtTurnsToBrothers true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EldestRefusingBothHalitzaAndLevirate
