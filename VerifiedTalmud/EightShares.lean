import VerifiedTalmud.Catalog

namespace Talmud.EightShares
open Catalog

/- SOURCE: Shabbat 133b:17.
MODELING: Analyze only the seven-to-one proportion in Abaye’s report as an abstract integer partition. -/

def partitionRule (p : Person) (first : Nat) (second : Nat) (total : Nat) := p=abaye ∧ first=7*second ∧ total=first+second

theorem totalForm (first : Nat) (second : Nat) (total : Nat) : partitionRule abaye first second total → total=8*second := by
  unfold partitionRule at *
  grind

theorem uniqueness (first : Nat) (second : Nat) (total : Nat) : partitionRule abaye first second total → ∀ a b : Nat, partitionRule abaye a b total → a=first ∧ b=second := by
  unfold partitionRule at *
  grind

end Talmud.EightShares
