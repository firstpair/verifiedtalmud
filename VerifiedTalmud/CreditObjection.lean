import VerifiedTalmud.Catalog
/-! 63b:4–8. ARGUMENT Contrast Hisda’s proposed distinction with Rava’s guarantee argument, limited to the unallocated debt. -/
namespace Talmud.CreditObjection
open Catalog

def obligated (p : Person) (regular : Bool) := regular = true ∨ p = «rava»

theorem divide (r : Bool) : (obligated «rava» r ∧ ¬obligated «rav-chisda» r) ↔ r = false := by
  have h : «rav-chisda» ≠ «rava» := by decide
  simp [obligated,h]

theorem all (p : Person) : (∀ r, obligated p r) ↔ p = «rava» := by
  constructor
  · intro h; exact (h false).resolve_left (by decide)
  · intro h r; exact Or.inr h

end Talmud.CreditObjection
