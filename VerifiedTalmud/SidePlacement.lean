import VerifiedTalmud.Catalog

namespace Talmud.SidePlacement
open Catalog

/- SOURCE: Tamid 27a:16–17.
MODELING: Test Rav Pappa's transfer of placement beside the head to tefillin. Roll denotes a possibility and concern a legally operative objection in this setting. -/

def caseTest (p : Person) (side : Prop) (concern : Prop) (allowed : Prop) := p=«rav-pappa» ∧ side ∧ allowed ∧ ¬concern

def caution (side : Prop) (roll : Prop) (concern : Prop) := side ∧ roll → concern

theorem residualRisk (side : Prop) (roll : Prop) (concern : Prop) (allowed : Prop) : caseTest «rav-pappa» side concern allowed → (caution side roll concern ↔ ¬roll) := by
  unfold caseTest caution at *
  grind

theorem scopeOfPermission (side : Prop) (roll : Prop) (concern : Prop) (allowed : Prop) : caseTest «rav-pappa» side concern allowed → roll → ¬caution side roll concern ∧ ¬(side ∧ roll → ¬allowed) := by
  unfold caseTest caution at *
  grind

end Talmud.SidePlacement
