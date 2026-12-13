import VerifiedTalmud.Catalog

namespace Talmud.ContestedDebtDivision
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:1:4.
MODELING: Test the split in the supplied Rabban Shimon ben Gamliel reading on the face value of the document, in whole units. Distinguish division from Rabbi's authentication procedure. -/

def split (p : Person) (face : Nat) (lender : Nat) (debtor : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ lender+debtor=face ∧ lender=debtor

theorem indivisibility (face : Nat) (lender : Nat) (debtor : Nat) : split «rabban-shimon-b-gamliel-(ii)» face lender debtor → ∀ n, face≠2*n+1 := by
  unfold split at *
  grind

theorem fixedShare (face : Nat) (lender : Nat) (debtor : Nat) : split «rabban-shimon-b-gamliel-(ii)» face lender debtor → ∀ l d, split «rabban-shimon-b-gamliel-(ii)» face l d → l=lender ∧ d=debtor := by
  unfold split at *
  grind

end Talmud.ContestedDebtDivision
