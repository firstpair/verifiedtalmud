import VerifiedTalmud.Catalog
/-! 3:10. Aha transmits Yose ben Nehorai’s educational qualification. Distinguish prompting from substitution. -/
namespace Talmud.MinorPrompt
open Catalog

def discharged (p : Person) (obliged repeats : Bool) : Prop :=
  p = «rav-aha» ∧ (obliged = true ∨ repeats = true)
theorem depends (r : Bool) : discharged «rav-aha» false r ↔ r = true := by simp [discharged]
theorem difference (b : Bool) :
    (discharged «rav-aha» b true ∧ ¬ discharged «rav-aha» b false) ↔ b = false := by
  cases b <;> simp [discharged]

end Talmud.MinorPrompt
