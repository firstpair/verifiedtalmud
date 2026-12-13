import VerifiedTalmud.Catalog

namespace Talmud.BrokerageAdvantage
open Catalog

/- SOURCE: Bava Metzia 63b:5.
MODELING: Rava answers by adding a broker's payment. Rav Ashi eliminates the comparison fee for ready cash. Compare only this cost component. -/

def first (p : Person) (price : Nat) (fee : Nat) (paid : Nat) := p=rava ∧ price+paid<price+fee

def cash (p : Person) (price : Nat) (paid : Nat) := p=«rav-ashi» ∧ price+paid<price

theorem whenTheObjectionSurvives (price : Nat) (fee : Nat) (paid : Nat) : first rava price fee paid ∧ ¬cash «rav-ashi» price paid ↔ paid<fee := by
  unfold first cash at *
  grind

theorem costParity (price : Nat) (fee : Nat) (paid : Nat) : price+paid=price+fee ∧ price+paid=price ↔ paid=0 ∧ fee=0 := by
  grind

end Talmud.BrokerageAdvantage
