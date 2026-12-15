import VerifiedTalmud.Catalog
/-! 20a:23–25. Distinguish holding the mixture in a vessel from stirring with an implement. The stricter reading also requires the implement. Even with a cup for inspection and a vessel holding the mixture, stirring by hand still separates the readings. The question remains open. -/
namespace Talmud.TheCupAndTheUnresolvedStirringQuestion
open Catalog

def paragraph23 : List String := ["תניא", "אידך", "וכמימי", "אדמה", "מביא", "אדמה", "שמנה", "מבקעת", "בית", "כרם", "ומציף", "עליה", "מים", "כקליפת", "השום", "ואין", "שיעור", "למים", "משום", "דאין", "שיעור", "לעפר", "ואין", "בודקין", "אותן", "צלולין", "אלא", "עכורין", "צללו", "חוזר", "ועוכרן", "וכשהוא", "עוכרן", "אין", "עוכרן", "ביד", "אלא", "בכלי"]
def paragraph24 : List String := ["איבעיא", "להו", "אין", "עוכרין", "אותן", "ביד", "אלא", "בכלי", "דלא", "לרמיה", "בידיה", "ולעכרינהו", "אבל", "במנא", "כי", "עכר", "ליה", "בידיה", "שפיר", "דמי", "או", "דלמא", "דלא", "לעכרינהו", "בידיה", "אלא", "במנא"]
def paragraph25 : List String := ["ת\"ש", "כשהוא", "בודקן", "אין", "בודקן", "אלא", "בכוס", "ועדיין", "תבעי", "לך", "בדיקה", "בכוס", "עכירה", "במאי", "תיקו"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev stirring (strict vessel tool : Bool) := vessel && (!strict || tool)
abbrev acceptable (strict vessel tool cup : Bool) := stirring strict vessel tool && cup

theorem textualCase (v t : Bool) :
    ((words.drop 33).take 5 = ["אין", "עוכרן", "ביד", "אלא", "בכלי"] ∧
     (words.drop 50).take 8 = ["אבל", "במנא", "כי", "עכר", "ליה", "בידיה", "שפיר", "דמי"] ∧
     (words.drop 58).take 7 = ["או", "דלמא", "דלא", "לעכרינהו", "בידיה", "אלא", "במנא"]) ∧
    (stirring false v t ≠ stirring true v t ↔ v = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 66).take 6 = ["כשהוא", "בודקן", "אין", "בודקן", "אלא", "בכוס"] ∧
     (words.drop 75).take 5 = ["בדיקה", "בכוס", "עכירה", "במאי", "תיקו"]) ∧
    (acceptable false true t true ≠ acceptable true true t true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheCupAndTheUnresolvedStirringQuestion
