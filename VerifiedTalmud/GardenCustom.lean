import VerifiedTalmud.Catalog
/-! 1:2:1–2. The anonymous teaching distinguishes gardens from open fields. -/
namespace Talmud.GardenCustom
open Catalog

def compel (garden customary : Bool) := garden || customary
theorem location (c : Bool) : compel true c ≠ compel false c ↔ c = false := by cases c <;> decide
theorem custom (g : Bool) : compel g true ≠ compel g false ↔ g = false := by cases g <;> decide
theorem excluded (g c : Bool) : compel g c = false ↔ g = false ∧ c = false := by
  cases g <;> cases c <;> decide

end Talmud.GardenCustom
