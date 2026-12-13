import VerifiedTalmud.Catalog

namespace Talmud.SeizedMovables
open Catalog

/- SOURCE: Ketubot 96a:10–11.
MODELING: Mar bar Rav Ashi argues parity for assets already seized. The report in Rava’s name instead denies retention for the contract. -/

def parity (p : Person) (support : Prop) (contract : Prop) := p=«mar-b-rav-ashi» ∧ (support → contract)

def decision (p : Person) (contract : Prop) := p=rava ∧ ¬contract

theorem sharedPremise (support : Prop) (contract : Prop) : support → decision rava contract → ¬parity «mar-b-rav-ashi» support contract := by
  unfold parity decision at *
  grind

theorem exactClash (support : Prop) (contract : Prop) : parity «mar-b-rav-ashi» support contract → (decision rava contract ↔ ¬support ∧ ¬contract) := by
  unfold parity decision at *
  grind

end Talmud.SeizedMovables
