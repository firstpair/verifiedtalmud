import VerifiedTalmud.Catalog
/-! 63a:3. Fasting held fixed. The response distinguishes intermittent dozing from uninterrupted wakefulness. -/
namespace Talmud.NightDozing
open Catalog

inductive Rest where | awake | doze | sleep deriving DecidableEq
def test (p : Person) (midnight : Bool) (r : Rest) := p = «rabbi-yochanan-b-napacha» ∧ midnight = true ∧ r ≠ .awake
theorem same (m : Bool) : test «rabbi-yochanan-b-napacha» m .doze ↔ test «rabbi-yochanan-b-napacha» m .sleep := by simp [test]
theorem insufficient (r : Rest) : ¬ test «rabbi-yochanan-b-napacha» false r ∧ (test «rabbi-yochanan-b-napacha» true r ↔ r ≠ .awake) := by
  simp [test]

end Talmud.NightDozing
