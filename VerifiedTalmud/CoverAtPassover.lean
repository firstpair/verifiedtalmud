import VerifiedTalmud.Catalog
/-! 2:2:4. The case of leaven rolling from a neighboring roof. Record the special treatment on Shabbat and festivals. -/
namespace Talmud.CoverAtPassover
open Catalog

def covers (p : Person) (shabbat festival : Bool) := p = «rav» ∧ (shabbat = true ∨ festival = true)
theorem ordinary (a b : Bool) : ¬ covers «rav» a b ↔ a = false ∧ b = false := by simp [covers]
theorem pivotal (b : Bool) : (covers «rav» true b ∧ ¬ covers «rav» false b) ↔ b = false := by simp [covers]

end Talmud.CoverAtPassover
