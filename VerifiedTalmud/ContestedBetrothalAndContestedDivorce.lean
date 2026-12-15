import VerifiedTalmud.Catalog
/-! 22b:11. Status 2 is “may not marry”, 1 “must leave her husband”, 0 “may stay”; the flags mark a dispute about divorce (rather than betrothal) and that she already married. Either way she may not marry at first. If married after a contested betrothal she stays; after a contested divorce she must leave. -/
namespace Talmud.ContestedBetrothalAndContestedDivorce
open Catalog

def words : List String := ["תנו", "רבנן", "שנים", "אומרים", "נתקדשה", "ושנים", "אומרים", "לא", "נתקדשה", "הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "לא", "תצא", "שנים", "אומרים", "נתגרשה", "ושנים", "אומרים", "לא", "נתגרשה", "הרי", "זו", "לא", "תנשא", "ואם", "נשאת", "תצא"]

abbrev status (aboutDivorce married : Bool) : Nat := if !married then 2 else if aboutDivorce then 1 else 0

theorem textualCase (d : Bool) :
    ((words.drop 2).take 7 = ["שנים", "אומרים", "נתקדשה", "ושנים", "אומרים", "לא", "נתקדשה"]) ∧
    (status d false = 2 ∧ status false true = 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 20).take 4 = ["ושנים", "אומרים", "לא", "נתגרשה"]) ∧
    (status true true = 1 ∧ status true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContestedBetrothalAndContestedDivorce
