import VerifiedTalmud.Catalog

namespace Talmud.AdmonLoss
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:1:1.
MODELING: Admon objects to sons losing under the scarce-estate priority. Assume maintenance is paid first up to available assets. The original endorsement reads Rabban Gamliel. -/

def priority (p : Person) (assets : Nat) (maintenance : Nat) (balance : Nat) := p=«admon» ∧ balance=assets-maintenance

theorem wholeExclusion (assets : Nat) (maintenance : Nat) (balance : Nat) : priority «admon» assets maintenance balance → (balance=0 ↔ assets≤maintenance) := by
  unfold priority at *
  grind

theorem firstRemainder (assets : Nat) (maintenance : Nat) (balance : Nat) : priority «admon» assets maintenance balance → (balance=0 ∧ 0<assets+1-maintenance ↔ assets=maintenance) := by
  unfold priority at *
  grind

end Talmud.AdmonLoss
