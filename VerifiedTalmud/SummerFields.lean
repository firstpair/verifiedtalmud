import VerifiedTalmud.Catalog
/-! 153b:4–5. Elazar invokes the seasonal classification of an expanse of fields. -/
namespace Talmud.SummerFields
open Catalog

def privateArea (p : Person) (rainy shabbat : Bool) := p = «rabbi-elazar-b-pedat» ∧ (rainy = true ∨ shabbat = true)
theorem disagreement (r : Bool) :
    (privateArea «rabbi-elazar-b-pedat» r true ∧ ¬ privateArea «rabbi-elazar-b-pedat» r false) ↔ r = false := by simp [privateArea]
theorem infer (s : Bool) : (privateArea «rabbi-elazar-b-pedat» true s ↔ privateArea «rabbi-elazar-b-pedat» false s) ↔ s = true := by
  simp [privateArea]

end Talmud.SummerFields
