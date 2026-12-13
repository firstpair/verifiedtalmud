import VerifiedTalmud.Catalog
/-! 119a:11. Concern about a minority in the two clauses of this particular report. -/
namespace Talmud.MinoritySeverityReport
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "רישא", "דאיסור", "כרת", "חששו", "סיפא", "דאיסור", "לאו", "לא", "חששו"]

def named (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false
def matchesReport (first second : Bool) := first && !second

theorem reading (a b : Bool) :
    named «rav-nachman-b-yaakov» = true ∧
    named «rabbah-b-avuha» = true ∧
    (words.drop 7).take 4 = ["רישא", "דאיסור", "כרת", "חששו"] ∧
    (words.drop 11).take 5 = ["סיפא", "דאיסור", "לאו", "לא", "חששו"] ∧
    (matchesReport a b = true ↔ a = true ∧ b = false) := by
  cases a <;> cases b <;> decide

theorem uniformFails (a : Bool) :
    named «rav-nachman-b-yaakov» = true ∧
    named «rabbah-b-avuha» = true ∧
    (words.drop 10).take 1 = ["חששו"] ∧
    (words.drop 14).take 2 = ["לא", "חששו"] ∧
    (matchesReport a a = false) := by
  cases a <;> decide

end Talmud.MinoritySeverityReport
