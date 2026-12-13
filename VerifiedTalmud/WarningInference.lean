import VerifiedTalmud.Catalog

namespace Talmud.WarningInference
open Catalog
set_option autoImplicit false

def meaningOfWarning (p : Person) (w l : Prop) := p=«rav-nahman-b-yitzhak» ∧ (w → l)

theorem objection (w l : Prop) (h : meaningOfWarning «rav-nahman-b-yitzhak» w l) (x : w) : ¬(w ∧ ¬l) ∧ l := by
  unfold meaningOfWarning at *
  grind

theorem contrast (w l : Prop) (h : meaningOfWarning «rav-nahman-b-yitzhak» w l) (n : ¬l) : ¬w ∧ meaningOfWarning «rav-nahman-b-yitzhak» False True := by
  unfold meaningOfWarning at *
  grind

end Talmud.WarningInference
