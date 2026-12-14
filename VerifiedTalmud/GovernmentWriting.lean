import VerifiedTalmud.Catalog

namespace Talmud.GovernmentWriting
open Catalog

/- SOURCE: Shabbat 11a:5.
MODELING: Interpret Rav's hyperbole as exceeding a posited maximum writing capacity. No actual upper bound or historical volume is asserted. -/

def limitRule (p : Person) (capacity : Nat) (needed : Nat) := p=rav ∧ capacity<needed

theorem smallerBudgets (capacity : Nat) (needed : Nat) : limitRule rav capacity needed → ∀ n : Nat, n≤capacity → n<needed := by
  unfold limitRule at *
  grind

theorem exactShortfall (capacity : Nat) (needed : Nat) : limitRule rav capacity needed → ∀ d : Nat, needed≤capacity+d ↔ needed-capacity≤d := by
  unfold limitRule at *
  grind

end Talmud.GovernmentWriting
