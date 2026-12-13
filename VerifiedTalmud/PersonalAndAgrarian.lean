import VerifiedTalmud.Catalog
/-! 37a:3. Rav Yehuda’s general distinction, before consideration of individually enumerated exceptions. -/
namespace Talmud.PersonalAndAgrarian
open Catalog

def applies (p : Person) (personal localLand : Bool) := p = «rav-yehudah-b-yechezkel» && (personal || localLand)
theorem travel (f : Bool) : (applies «rav-yehudah-b-yechezkel» f true = applies «rav-yehudah-b-yechezkel» f false) ↔ f = true := by
  cases f <;> decide
theorem location (here : Bool) : (applies «rav-yehudah-b-yechezkel» true here ≠ applies «rav-yehudah-b-yechezkel» false here) ↔ here = false := by
  cases here <;> decide

end Talmud.PersonalAndAgrarian
