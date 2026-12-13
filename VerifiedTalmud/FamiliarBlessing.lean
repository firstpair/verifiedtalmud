import VerifiedTalmud.Catalog
/-! 24b:12. The stated eye condition and familiarity are the only features in this particular objection. -/
namespace Talmud.FamiliarBlessing
open Catalog

def bars (p : Person) (tears known : Bool) := p = «rav-huna» ∧ tears = true ∧ known = false
theorem exception (t k : Bool) : (t = true ∧ ¬ bars «rav-huna» t k) ↔ t = true ∧ k = true := by
  cases t <;> cases k <;> simp [bars]
theorem recover (t : Bool) : (bars «rav-huna» t false ∧ ¬ bars «rav-huna» t true) ↔ t = true := by simp [bars]

end Talmud.FamiliarBlessing
