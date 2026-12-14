import VerifiedTalmud.Catalog

namespace Talmud.GallnutPriceReport
open Catalog

/- SOURCE: Shevuot 42a:1.
MODELING: Use the price discrepancy in Rava's case for a common number of kav. This arithmetic does not establish the separate inference about memory. -/

def report (p : Person) (units : Nat) (claimed : Nat) (attested : Nat) := p=rava ∧ claimed=6*units ∧ attested=4*units

theorem priceGap (units : Nat) (claimed : Nat) (attested : Nat) : report rava units claimed attested → 2*(claimed-attested)=attested := by
  unfold report at *
  grind

theorem determiningVolume (units : Nat) (claimed : Nat) (attested : Nat) : report rava units claimed attested → ∀ n a b : Nat, report rava n a b → claimed-attested=a-b → units=n := by
  unfold report at *
  grind

end Talmud.GallnutPriceReport
