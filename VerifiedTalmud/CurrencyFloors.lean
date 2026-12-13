import VerifiedTalmud.Catalog

namespace Talmud.CurrencyFloors
open Catalog

/- SOURCE: Kiddushin 2a:1.
MODELING: The schools differ over dinar versus peruta. Use perutot as units and leave dinar conversion open. One Italian issar is eight units. -/

def currencyFloors (value : Nat) (dinar : Nat) := 1≤value ∧ value<dinar

theorem criterion (dinar : Nat) : currencyFloors 8 dinar ↔ 8<dinar := by
  unfold currencyFloors at *
  grind

theorem consequence (value : Nat) (dinar : Nat) (h : currencyFloors value dinar) : currencyFloors 1 dinar := by
  unfold currencyFloors at *
  grind

/- SOURCE: Kiddushin 2a:4–5.
MODELING: Abraham’s field supplies two connected textual arguments. Taking is linked to money, and the transaction itself is called acquisition. Track both uses separately. -/

def fieldArgument (p : Person) (shared : Prop) (money : Prop) (purchase : Prop) (moneySupport : Prop) (termSupport : Prop) := p=«abraham» ∧ ((moneySupport ↔ shared ∧ money) ∧ (termSupport ↔ shared ∧ purchase))

theorem fieldArgumentCase (shared : Prop) (money : Prop) (purchase : Prop) : fieldArgument «abraham» shared money purchase True True ↔ shared ∧ money ∧ purchase := by
  unfold fieldArgument at *
  grind

theorem fieldArgumentResult (shared : Prop) (money : Prop) (purchase : Prop) : fieldArgument «abraham» shared money purchase True False ↔ shared ∧ money ∧ ¬purchase := by
  unfold fieldArgument at *
  grind

end Talmud.CurrencyFloors
