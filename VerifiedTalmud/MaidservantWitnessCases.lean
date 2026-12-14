import VerifiedTalmud.Catalog

namespace Talmud.MaidservantWitnessCases
open Catalog
set_option autoImplicit false

def allowed (p : Person) (c h : Prop) := ¬h ∨ (p=«rav-pappi» ∧ c)

theorem gap (c h : Prop) : (allowed «rav-pappi» c h ∧ ¬allowed «rav-pappa» c h) ↔ c ∧ h := by
  have distinct : «rav-pappi» ≠ «rav-pappa» := by decide
  unfold allowed at *
  grind

theorem subset (c h : Prop) (x : allowed «rav-pappa» c h) : allowed «rav-pappi» c h ∧ allowed «rav-pappi» (¬c) h := by
  have distinct : «rav-pappi» ≠ «rav-pappa» := by decide
  unfold allowed at *
  grind

end Talmud.MaidservantWitnessCases
