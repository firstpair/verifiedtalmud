import VerifiedTalmud.Catalog

namespace Talmud.PermittedCompensation
open Catalog

/- SOURCE: Avodah Zarah 62a:7.
MODELING: Abaye distinguishes a permissible gift form from a commercial payment. Model his proposed reconciliation of receipt and the commerce restriction. -/

def permittedCompensation (p : Person) (received : Prop) (gift : Prop) (commercial : Prop) := p=abaye ∧ (received ∧ (gift ↔ ¬commercial))

theorem criterion (received : Prop) (gift : Prop) (commercial : Prop) : permittedCompensation abaye received gift commercial ∧ ¬commercial ↔ received ∧ gift ∧ ¬commercial := by
  unfold permittedCompensation at *
  grind

theorem consequence (received : Prop) (gift : Prop) (commercial : Prop) : permittedCompensation abaye received gift commercial ↔ permittedCompensation abaye received (¬gift) (¬commercial) := by
  unfold permittedCompensation at *
  grind

end Talmud.PermittedCompensation
