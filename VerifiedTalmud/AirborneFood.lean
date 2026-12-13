import VerifiedTalmud.Catalog
/-! 65a:4. Abaye’s diagnostic criterion only. No claim that it suffices to classify a bird in every respect. -/
namespace Talmud.AirborneFood
open Catalog

def patternSeen (p : Person) (catches eats : Bool) := p = «abaye» && catches && eats


theorem countercase (c e : Bool) :
    (c = true ∧ patternSeen «abaye» c e = false) ↔ c = true ∧ e = false := by cases c <;> cases e <;> decide

theorem detect (c : Bool) :
    (patternSeen «abaye» c false ≠ patternSeen «abaye» c true) ↔ c = true := by cases c <;> decide

end Talmud.AirborneFood
