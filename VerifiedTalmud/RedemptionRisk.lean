import VerifiedTalmud.Catalog

namespace Talmud.RedemptionRisk
open Catalog
set_option autoImplicit false

def risk (p : Person) (r b t : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (r ∧ b ∧ ¬t)

theorem effect (r b t : Prop) (h : risk «rabbi-eliezer-b-hyrcanus» r b t) : (r ↔ ¬t) ∧ (b ↔ r) := by
  unfold risk at *
  grind

theorem separate (r b t : Prop) (h : risk «rabbi-eliezer-b-hyrcanus» r b t) : ¬risk «rabbi-eliezer-b-hyrcanus» r (¬b) t ∧ ¬risk «rabbi-eliezer-b-hyrcanus» r b (¬t) ∧ r := by
  unfold risk at *
  grind

end Talmud.RedemptionRisk
