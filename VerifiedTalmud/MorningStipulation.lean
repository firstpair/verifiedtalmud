import VerifiedTalmud.Catalog

namespace Talmud.MorningStipulation
open Catalog
set_option autoImplicit false

def meal (p : Person) (t d c : Nat) (slept stipulated : Prop) := (p=«rabi» ∧ t<d) ∨ (p=«rabban-shimon-b-gamliel-(ii)» ∧ t<c ∧ (slept → stipulated))

theorem window (t d c : Nat) (a b : Prop) : meal «rabi» t d c a b ∧ ¬meal «rabban-shimon-b-gamliel-(ii)» t d c a b ↔ t<d ∧ (c≤t ∨ a ∧ ¬b) := by
  have distinct : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold meal at *
  grind

theorem stipulation (t d c : Nat) (a : Prop) : meal «rabban-shimon-b-gamliel-(ii)» t d c a True ∧ ¬meal «rabban-shimon-b-gamliel-(ii)» t d c a False ↔ t<c ∧ a := by
  have distinct : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold meal at *
  grind

end Talmud.MorningStipulation
