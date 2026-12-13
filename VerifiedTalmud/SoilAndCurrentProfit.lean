import VerifiedTalmud.Catalog

namespace Talmud.SoilAndCurrentProfit
open Catalog

/- SOURCE: Bava Metzia 104b:11–12.
MODELING: In the equal-yield case compare the proposed soil allowance with Ashi's rejection. Gross denotes the owner's expected share and the proposed deduction cannot exceed it. -/

def proposal (gross : Nat) (deduction : Nat) (owner : Nat) := owner+deduction=gross

def current (p : Person) (gross : Nat) (owner : Nat) := p=«rav-ashi» ∧ owner=gross

theorem conditionsForAgreement (gross : Nat) (deduction : Nat) (owner : Nat) : proposal gross deduction owner ∧ current «rav-ashi» gross owner ↔ owner=gross ∧ deduction=0 := by
  unfold proposal current at *
  grind

theorem quantifyingTheDispute (gross : Nat) (deduction : Nat) (owner : Nat) : proposal gross deduction owner → owner<gross → ∀ n, current «rav-ashi» gross n → n-owner=deduction ∧ 0<deduction := by
  unfold proposal current at *
  grind

end Talmud.SoilAndCurrentProfit
