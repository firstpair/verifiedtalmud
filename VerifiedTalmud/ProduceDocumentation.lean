import VerifiedTalmud.Catalog

namespace Talmud.ProduceDocumentation
open Catalog
set_option autoImplicit false

def evidence (p : Person) (h l d : Prop) := p=«rav-zevid» ∧ (h ∧ (l → d))

theorem split (h d : Prop) : (evidence «rav-zevid» h False d ∧ ¬evidence «rav-zevid» h True d) ↔ h ∧ ¬d := by
  unfold evidence at *
  grind

theorem defect (h l : Prop) (x : ¬evidence «rav-zevid» h l False) : (evidence «rav-zevid» h l True ↔ h ∧ l) := by
  unfold evidence at *
  grind

end Talmud.ProduceDocumentation
