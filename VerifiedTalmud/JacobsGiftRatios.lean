import VerifiedTalmud.Catalog

namespace Talmud.JacobsGiftRatios
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:7:6.
MODELING: Apply the reported ratios to the stated female counts. Exclude the camel group because the comparison is not exposed in the same manner. -/

def account (p : Person) (bucks : Nat) (rams : Nat) (bulls : Nat) (donkeys : Nat) := p=Person.eliezer ∧ 10*bucks=200 ∧ 10*rams=200 ∧ 4*bulls=40 ∧ 2*donkeys=20

theorem equalMaleGroups (bucks : Nat) (rams : Nat) (bulls : Nat) (donkeys : Nat) : account Person.eliezer bucks rams bulls donkeys → bulls=donkeys ∧ bucks=2*bulls := by
  unfold account at *
  grind

theorem jointCount (bucks : Nat) (rams : Nat) (bulls : Nat) (donkeys : Nat) : account Person.eliezer bucks rams bulls donkeys → bucks+rams+bulls+donkeys=60 ∧ bucks+rams=2*(bulls+donkeys) := by
  unfold account at *
  grind

end Talmud.JacobsGiftRatios
