import VerifiedTalmud.Catalog

namespace Talmud.StainAttribution
open Catalog
set_option autoImplicit false

def effect (p : Person) (l b : Prop) := (p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬l ∧ b) ∨ (p=«rabi» ∧ l ∧ b)

theorem agreement (l b : Prop) : (effect «rabban-shimon-b-gamliel-(ii)» l b ∨ effect «rabi» l b) ↔ b := by
  have distinct : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  unfold effect at *
  grind

theorem identify (p : Person) (l b : Prop) (x : effect p l b) : (l ↔ p=«rabi») ∧ (¬l ↔ p=«rabban-shimon-b-gamliel-(ii)») := by
  have distinct : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  unfold effect at *
  grind

end Talmud.StainAttribution
