import VerifiedTalmud.Catalog

namespace Talmud.TermComparison
open Catalog

/- SOURCE: Kiddushin 14b:9–12.
MODELING: Compare only terms of six years or longer. Follow the first tanna’s exception as explained in Abaye’s name. Use the competing six-year restriction as a benchmark. -/

def fits (p : Person) (court : Prop) (years : Nat) := p=abaye ∧ 6≤years ∧ (court → years=6)

theorem gap (c : Prop) (n : Nat) : fits abaye c n ∧ n≠6 ↔ ¬c ∧ 6<n := by
  unfold fits at *
  grind

theorem common (n : Nat) : fits abaye True n ∧ fits abaye False n ↔ n=6 := by
  unfold fits at *
  grind

end Talmud.TermComparison
