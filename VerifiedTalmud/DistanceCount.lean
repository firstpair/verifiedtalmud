import VerifiedTalmud.Catalog
/-! 7a:5. Journey already begun, in a place that does not reckon distances in parasangs. -/
namespace Talmud.DistanceCount
open Catalog

def words : List String := ["אמר", "רבא", "שהחזיק", "בדרך", "וליהוי", "כל", "פרסה", "ופרסה", "אמר", "רב", "פפא", "באתרא", "דלא", "מני", "פרסי"]

def journey (a b : Person) (started counts : Bool) :=
  (a,b) = («rava»,«rav-pappa») ∧ started = true ∧ counts = false
theorem setting : journey «rava» «rav-pappa» true false ∧ words.drop 11 = ["באתרא","דלא","מני","פרסי"] := by
  exact ⟨by simp [journey],by decide⟩
theorem both (s c : Bool) : ¬ journey «rava» «rav-pappa» s c ↔ s = false ∨ c = true := by
  cases s <;> cases c <;> simp [journey]

end Talmud.DistanceCount
