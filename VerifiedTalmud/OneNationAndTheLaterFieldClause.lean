import VerifiedTalmud.Catalog
/-! 14a:3–4. The example distinguishes priestly sanctity within one people. Compare a shared nation test with a stricter test also requiring equal rank. The alternative explanation limits examples to those eligible for both the earlier clause and the ancestral field clause. -/
namespace Talmud.OneNationAndTheLaterFieldClause
open Catalog

def paragraph3 : List String := ["ולא", "והא", "קתני", "הגדולה", "שבכהונה", "ואת", "הקטנה", "שבישראל", "התם", "חד", "אומה", "הוא", "אלא", "מקדיש", "הוא", "דקדישי", "כהנים", "טפי"]
def paragraph4 : List String := ["ואיבעית", "אימא", "איידי", "דקא", "בעי", "למתני", "סיפא", "שדה", "אחוזה", "דבישראל", "הוא", "דמשכחת", "לה", "בעובד", "כוכבים", "לא", "משכחת", "לה", "דלאו", "בני", "אחוזה", "נינהו", "משום", "הכי", "קתני", "לה", "בישראל:"]

def words : List String := paragraph3 ++ paragraph4
abbrev compare1924 (sameNation sameRank : Bool) := sameNation && !sameRank

theorem textualCase (n r : Bool) :
    ((words.drop 8).take 10 = ["התם", "חד", "אומה", "הוא", "אלא", "מקדיש", "הוא", "דקדישי", "כהנים", "טפי"]) ∧
    (compare1924 n r = true ↔ n ≠ (n && r)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (e f : Bool) :
    ((words.drop 25).take 6 = ["שדה", "אחוזה", "דבישראל", "הוא", "דמשכחת", "לה"] ∧
     (words.drop 36).take 4 = ["דלאו", "בני", "אחוזה", "נינהו"]) ∧
    ((e && f) ≠ e ↔ e = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.OneNationAndTheLaterFieldClause
