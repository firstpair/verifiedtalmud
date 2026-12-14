import VerifiedTalmud.Catalog

namespace Talmud.UnknownMinorityCase
open Catalog
set_option autoImplicit false

def caseRule (p : Person) (y n d s : Prop) := p=«rav-sheshet» ∧ (¬(y ∧ n) ∧ (d ↔ y) ∧ (s ↔ y ∨ (¬n ∧ ¬y)))

theorem difference (y n d s : Prop) (h : caseRule «rav-sheshet» y n d s) : (d≠s ↔ ¬y ∧ ¬n) := by
  unfold caseRule at *
  grind

theorem ordering (y n d s : Prop) (h : caseRule «rav-sheshet» y n d s) : (d → s) ∧ (¬s ↔ n) := by
  unfold caseRule at *
  grind

end Talmud.UnknownMinorityCase
