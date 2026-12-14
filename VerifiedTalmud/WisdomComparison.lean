import VerifiedTalmud.Catalog

namespace Talmud.WisdomComparison
open Catalog

/- SOURCE: Bava Batra 12a:14.
MODELING: Represent Amemar's rule for the direction of comparison on a numerical rank scale. Larger values denote higher rank. -/

def compared (p : Person) (wise : Nat) (prophet : Nat) := p=«amemar» ∧ prophet<wise

theorem asymmetry (wise : Nat) (prophet : Nat) : compared «amemar» wise prophet → ¬compared «amemar» prophet wise ∧ prophet≠wise := by
  unfold compared at *
  grind

theorem transitiveConsequence (wise : Nat) (prophet : Nat) (other : Nat) : compared «amemar» wise prophet → compared «amemar» other wise → prophet+2≤other := by
  unfold compared at *
  grind

end Talmud.WisdomComparison
