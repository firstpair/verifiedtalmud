import VerifiedTalmud.Catalog

namespace Talmud.LeviratePreliminaryAct
open Catalog
set_option autoImplicit false

def inference (p : Person) (m b u : Prop) := p=«rav-nachman-b-yaakov» ∧ (u ↔ ¬m ∧ ¬b)

theorem isolate (b u : Prop) (x : inference «rav-nachman-b-yaakov» False b u) (h : u) : ¬b ∧ ¬(inference «rav-nachman-b-yaakov» True b u) := by
  unfold inference at *
  grind

theorem limit (b : Prop) : inference «rav-nachman-b-yaakov» True b False ∧ (inference «rav-nachman-b-yaakov» False b False ↔ b) := by
  unfold inference at *
  grind

end Talmud.LeviratePreliminaryAct
