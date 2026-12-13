import VerifiedTalmud.Catalog
/-! 65b:3-4. Rav Ḥisda’s account of the disagreement about which elements are indispensable. Other conditions are fixed. -/
namespace Talmud.SqueezingCondition
open Catalog

def sufficient (reporter : Person) (view : Option Person) (done : Bool) :=
  decide (reporter = «rav-chisda») && (done || decide (view = some «rabbi-elazar-b-shimon»))

theorem point (done : Bool) :
    sufficient «rav-chisda» none done ≠ sufficient «rav-chisda» (some «rabbi-elazar-b-shimon») done ↔ done = false := by cases done <;> decide

theorem omission  :
    sufficient «rav-chisda» none false = false ∧ sufficient «rav-chisda» (some «rabbi-elazar-b-shimon») false = true := by decide

end Talmud.SqueezingCondition
