import VerifiedTalmud.Catalog
/-! 9a:11–14. Compare proposed bread and actual libations against the original Paschal duties in that order. Require incoming surplus to impose no greater bread duty than surplus of a thanks offering itself. -/
namespace Talmud.BreadAndLibationsOfSurplusOfferings
open Catalog

def paragraph11 : List String := ["ואימא", "שחטיה", "לשם", "תודה", "ליהוי", "כי", "תודה", "למאי", "הילכתא", "להטעינו", "לחם"]
def paragraph12 : List String := ["מי", "איכא", "מידי", "דפסח", "גופיה", "לא", "בעי", "לחם", "ומותרו", "בעי", "לחם"]
def paragraph13 : List String := ["אי", "הכי", "השתא", "נמי", "מי", "איכא", "מידי", "דפסח", "גופיה", "לא", "בעי", "נסכים", "ומותרו", "בעי", "נסכים"]
def paragraph14 : List String := ["אנן", "הכי", "קאמרינן", "מי", "איכא", "מידי", "דמותר", "תודה", "עצמה", "לא", "בעי", "לחם", "ואילו", "מותר", "דאתיא", "להו", "מעלמא", "בעיא", "לחם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev addedDuty (original surplus : Bool) := !original && surplus
abbrev breadBound (own other : Bool) := !other || own

theorem textualCase (b : Bool) :
    ((words.drop 14).take 8 = ["דפסח", "גופיה", "לא", "בעי", "לחם", "ומותרו", "בעי", "לחם"] ∧
     (words.drop 29).take 8 = ["דפסח", "גופיה", "לא", "בעי", "נסכים", "ומותרו", "בעי", "נסכים"]) ∧
    (addedDuty false b = addedDuty false true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 43).take 6 = ["דמותר", "תודה", "עצמה", "לא", "בעי", "לחם"] ∧
     (words.drop 50).take 6 = ["מותר", "דאתיא", "להו", "מעלמא", "בעיא", "לחם"]) ∧
    (breadBound false b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BreadAndLibationsOfSurplusOfferings
