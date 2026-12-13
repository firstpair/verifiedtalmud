import VerifiedTalmud.Catalog
/-! 9a:7–8. DISPUTE Abaye and Rav Hisda classify the mistake as compulsion. Rava classes it as close to intent. Restrict the liability comparison to the two speakers at 9a:8. -/
namespace Talmud.MistakenLicense
open Catalog

inductive Grade where
  | compelled
  | nearIntent
  deriving DecidableEq

abbrev weighs (p : Person) (g : Grade) :=
  (p = «rava» ∧ g = .nearIntent) ∨ ((p = «abaye» ∨ p = «rav-chisda») ∧ g = .compelled)

def consequence (g : Grade) : Bool := decide (g = .nearIntent)

theorem common (g : Grade) : weighs «abaye» g ↔ weighs «rav-chisda» g := by
  cases g <;> decide

theorem separate (p : Person) (g h : Grade) (hp : p = «abaye» ∨ p = «rav-chisda»)
    (hg : weighs p g) (hh : weighs «rava» h) : consequence g ≠ consequence h := by
  rcases hp with rfl|rfl <;> revert hg hh <;> cases g <;> cases h <;> decide

theorem identify (p : Person) (g : Grade) (h : weighs p g) (pair : p = «rava» ∨ p = «rav-chisda») :
    consequence g = false ↔ p = «rav-chisda» := by
  rcases pair with rfl|rfl <;> revert h <;> cases g <;> decide

end Talmud.MistakenLicense
