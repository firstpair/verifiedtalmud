import VerifiedTalmud.Catalog

namespace Talmud.GrainDenials
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 5:4:1.
MODELING: Count independent grain claims with blanket or itemized denials. Meir includes the singular names of each of the three grains. -/

def tally (p : Person) (generic : Nat) (specific : Nat) (total : Nat) := p=«rabbi-meir» ∧ total=generic+3*specific

theorem itemizationIncrement (generic : Nat) (specific : Nat) (total : Nat) : tally «rabbi-meir» generic specific total → total-(generic+specific)=2*specific := by
  unfold tally at *
  grind

theorem recovery (generic : Nat) (specific : Nat) (total : Nat) : tally «rabbi-meir» generic specific total → (total=2*(generic+specific) ↔ generic=specific) := by
  unfold tally at *
  grind

end Talmud.GrainDenials
