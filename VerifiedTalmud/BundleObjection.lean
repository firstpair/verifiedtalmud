import VerifiedTalmud.Catalog

namespace Talmud.BundleObjection
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:1:3.
MODELING: Test Nahman bar Isaac’s temporary bundle against Joshua ben Levi’s settlement rationale for refusing removal. Assume only incorporated material contributes here. -/

def broad (p : Person) (deposited : Prop) := p=«rav-nahman-b-yitzhak» ∧ deposited

def narrow (p : Person) (deposited : Prop) (incorporated : Prop) (settlement : Prop) := p=«rabbi-yehoshua-b-levi» ∧ deposited ∧ incorporated ∧ settlement

theorem extraRefusals (deposited : Prop) (incorporated : Prop) (settlement : Prop) : broad «rav-nahman-b-yitzhak» deposited ∧ ¬narrow «rabbi-yehoshua-b-levi» deposited incorporated settlement ↔ deposited ∧ (¬incorporated ∨ ¬settlement) := by
  unfold broad narrow at *
  grind

theorem qualifiedAgreement (deposited : Prop) (incorporated : Prop) (settlement : Prop) : incorporated → settlement → (narrow «rabbi-yehoshua-b-levi» deposited incorporated settlement ↔ broad «rav-nahman-b-yitzhak» deposited) := by
  unfold broad narrow at *
  grind

end Talmud.BundleObjection
