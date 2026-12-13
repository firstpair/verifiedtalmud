import VerifiedTalmud.Catalog

namespace Talmud.RenewedEligibility
open Catalog

/- SOURCE: Sukkah 33a:8.
MODELING: Rav Pappa’s inference against lasting disqualification for commandments. Assume other conditions fixed. -/

def restore (p : Person) (excluded : Prop) (removed : Prop) (due : Prop) := p=«rav-pappa» ∧ (excluded → removed → due)

def persistent (excluded : Prop) (due : Prop) := excluded → ¬due

theorem pointOfConflict (excluded : Prop) (removed : Prop) (due : Prop) : restore «rav-pappa» excluded removed due → persistent excluded due → removed → ¬excluded := by
  unfold restore persistent at *
  grind

theorem unresolvedBarrier (excluded : Prop) (removed : Prop) (due : Prop) : restore «rav-pappa» excluded removed due → excluded → ¬due → ¬removed := by
  unfold restore at *
  grind

end Talmud.RenewedEligibility
