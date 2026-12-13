import VerifiedTalmud.Catalog
/-! 93b:11. Test whether permission in the large court and prohibition in the small court settle the timing dispute. -/
namespace Talmud.CourtyardTiming
open Catalog

def allowed (p : Person) (large before : Bool) := large = true ∨ (p = «rabbah-b-nachmani» ∧ before = false)
theorem earlier (b : Bool) : allowed «rav-chisda» b true ↔ allowed «rabbah-b-nachmani» b true := by simp [allowed]
theorem separate (b t : Bool) : (allowed «rabbah-b-nachmani» b t ∧ ¬ allowed «rav-chisda» b t) ↔ b = false ∧ t = false := by
  have h : «rav-chisda» ≠ «rabbah-b-nachmani» := by decide
  cases b <;> cases t <;> simp [allowed,h]

end Talmud.CourtyardTiming
