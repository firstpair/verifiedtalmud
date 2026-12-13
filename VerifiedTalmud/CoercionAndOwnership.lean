import VerifiedTalmud.Catalog

namespace Talmud.CoercionAndOwnership
open Catalog

/- SOURCE: Avodah Zarah 54a:2–3.
MODELING: Compare Rami bar Hama's ownership reconstruction with Zeira's objection to prohibition under compulsion. Test the proposed consequences separately, not as final law. -/

def rami (p : Person) (own : Prop) (coerced : Prop) (excluded : Prop) := p=«rami-b-hama» ∧ (own ∧ coerced → excluded)

def objection (p : Person) (coerced : Prop) (excluded : Prop) := p=«rav-zera» ∧ (coerced → ¬excluded)

theorem inconsistentCase (own : Prop) (coerced : Prop) (excluded : Prop) : own → coerced → ¬(rami «rami-b-hama» own coerced excluded ∧ objection «rav-zera» coerced excluded) := by
  unfold rami objection at *
  grind

theorem possibleReconciliation (own : Prop) (coerced : Prop) (excluded : Prop) : coerced → (rami «rami-b-hama» own coerced excluded ∧ objection «rav-zera» coerced excluded ↔ ¬own ∧ ¬excluded) := by
  unfold rami objection at *
  grind

end Talmud.CoercionAndOwnership
