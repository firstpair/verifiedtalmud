import VerifiedTalmud.Catalog
/-! 14b:1. Keep the disputed phrase in the baraita. Accompaniment binds the timing to that of the animal offering. Independently brought libations permit the accompanying meal offering at night under this resolution. Only at night does the classification change the result. -/
namespace Talmud.LibationsWithOrWithoutAnOffering
open Catalog

def words : List String := ["ולא", "תיסמי", "מנחת", "נסכים", "ממתני'", "ולא", "קשיא", "כאן", "בנסכים", "הבאין", "עם", "הזבח", "כאן", "בנסכים", "הבאין", "בפני", "עצמן"]

abbrev time306 (accompanies daylight : Bool) := !accompanies || daylight

theorem textualCase (d : Bool) :
    ((words.drop 7).take 5 = ["כאן", "בנסכים", "הבאין", "עם", "הזבח"]) ∧
    (time306 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 12).take 5 = ["כאן", "בנסכים", "הבאין", "בפני", "עצמן"]) ∧
    (time306 false d ≠ time306 true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LibationsWithOrWithoutAnOffering
