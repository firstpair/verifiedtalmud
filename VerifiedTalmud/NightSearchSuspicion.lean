import VerifiedTalmud.Catalog
/-! 8b:3. The proposed danger is suspicion caused by using a lamp at night. The model contrasts only the two settings in the answer. Ordinary use by daylight lacks the unusual circumstance identified in the argument. -/
namespace Talmud.NightSearchSuspicion
open Catalog

def words : List String := ["מאי", "סכנה", "אי", "נימא", "סכנת", "כשפים", "כי", "אישתמיש", "היכי", "אישתמיש", "התם", "כי", "אישתמיש", "יממא", "ונהורא", "ולא", "מסיק", "אדעתיה", "הכא", "ליליא", "ושרגא", "הוא", "ומסיק", "אדעתיה"]

inductive Setting where
  | nightWithLamp
  | ordinaryDaylight
def arousesSuspicion : Setting → Bool
  | .nightWithLamp => true
  | .ordinaryDaylight => false

theorem textualCase  :
    ((words.drop 18).take 6 = ["הכא", "ליליא", "ושרגא", "הוא", "ומסיק", "אדעתיה"]) ∧
    (arousesSuspicion .nightWithLamp = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Setting) :
    ((words.drop 10).take 8 = ["התם", "כי", "אישתמיש", "יממא", "ונהורא", "ולא", "מסיק", "אדעתיה"]) ∧
    (arousesSuspicion x = false ↔ x = .ordinaryDaylight) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [arousesSuspicion]

end Talmud.NightSearchSuspicion
