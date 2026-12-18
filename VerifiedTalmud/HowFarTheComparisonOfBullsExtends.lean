import VerifiedTalmud.Catalog
/-! 108b:25–26. The pair records consecration of the largest and sale of the others. The objection applies both clauses to both cases. The answer limits sale to a mixture. Under the answer, changing a designation to a mixture preserves the first conclusion and changes the second. -/
namespace Talmud.HowFarTheComparisonOfBullsExtends
open Catalog

def paragraph25 : List String := ["מיתיבי", "שור", "בשוורי", "הקדש", "וכן", "שור", "של", "הקדש", "שנתערב", "באחרים", "הגדול", "שבהן", "הקדש", "וכולם", "ימכרו", "לצרכי", "עולות", "ודמיהן", "חולין"]
def paragraph26 : List String := ["תרגומא", "אשור", "של", "הקדש", "שנתערב", "באחרים", "והא", "וכן", "קאמר", "תרגומא", "אגדול:"]

def words : List String := paragraph25 ++ paragraph26
abbrev ruling1374 (broad mixed : Bool) := (true, broad || mixed)

theorem textualCase (m : Bool) :
    ((words.drop 10).take 7 = ["הגדול", "שבהן", "הקדש", "וכולם", "ימכרו", "לצרכי", "עולות"] ∧
     (words.drop 19).take 6 = ["תרגומא", "אשור", "של", "הקדש", "שנתערב", "באחרים"]) ∧
    (ruling1374 true m = ruling1374 false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 25).take 5 = ["והא", "וכן", "קאמר", "תרגומא", "אגדול:"]) ∧
    ((ruling1374 false m).1 = (ruling1374 false (!m)).1 ∧ (ruling1374 false m).2 ≠ (ruling1374 false (!m)).2) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HowFarTheComparisonOfBullsExtends
