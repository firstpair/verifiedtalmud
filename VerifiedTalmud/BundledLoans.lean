import VerifiedTalmud.Catalog

namespace Talmud.BundledLoans
open Catalog
set_option autoImplicit false

def returnTo (p : Person) (b l : Nat) (d : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ((b=1 ∧ l=3 ∧ d) ∨ (b=3 ∧ l=1 ∧ ¬d))

theorem role (b l : Nat) (d : Prop) (x : returnTo «rabban-shimon-b-gamliel-(ii)» b l d) : (d ↔ b<l) ∧ (¬d ↔ l<b) := by
  unfold returnTo at *
  grind

theorem dual (b l : Nat) (d : Prop) : returnTo «rabban-shimon-b-gamliel-(ii)» b l d ↔ returnTo «rabban-shimon-b-gamliel-(ii)» l b (¬d) := by
  unfold returnTo at *
  grind

end Talmud.BundledLoans
