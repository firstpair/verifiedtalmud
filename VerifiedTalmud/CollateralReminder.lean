import VerifiedTalmud.Catalog

namespace Talmud.CollateralReminder
open Catalog
set_option autoImplicit false

def balance (p : Person) (d c r : Nat) := 0<c ∧ c<d ∧ (p=«rabban-shimon-b-gamliel-(ii)» ∧ r=c ∨ p=«rabi» ∧ r=0)

theorem contrast (d c a b : Nat) (x : balance «rabban-shimon-b-gamliel-(ii)» d c a) (y : balance «rabi» d c b) : b<a ∧ a<d ∧ a-b=c := by
  have distinct : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  unfold balance at *
  grind

theorem half (d c r : Nat) (h : balance «rabban-shimon-b-gamliel-(ii)» d c r) (k : 2*c=d) : d-r=r ∧ 0<d-r := by
  have distinct : «rabban-shimon-b-gamliel-(ii)» ≠ «rabi» := by decide
  unfold balance at *
  grind

end Talmud.CollateralReminder
