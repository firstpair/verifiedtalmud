import VerifiedTalmud.Catalog

namespace Talmud.BeardTeaching
open Catalog
set_option autoImplicit false

def sources (p : Person) (h b f : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((h ∨ f) ∧ b)

theorem override (b f : Prop) : (sources «rabbi-eliezer-b-hyrcanus» False b f ∧ ¬sources «rabbi-eliezer-b-hyrcanus» False b False) ↔ b ∧ f := by
  unfold sources at *
  grind

theorem limits (h f : Prop) : ¬sources «rabbi-eliezer-b-hyrcanus» h False f ∧ (sources «rabbi-eliezer-b-hyrcanus» h True f ↔ h ∨ f) := by
  unfold sources at *
  grind

end Talmud.BeardTeaching
