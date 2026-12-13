import VerifiedTalmud.Catalog

namespace Talmud.ProjectionExtension
open Catalog

/- SOURCE: Bava Batra 59b:2.
MODELING: Abaye explains the original one-by-four privilege as allowing width four. Treat four as the extent of the reported grant, with no larger entitlement inferred. -/

def grant (p : Person) (length : Nat) (width : Nat) (added : Nat) := p=abaye ∧ length=4 ∧ width=1 ∧ width+added≤4

theorem additionalWidth (length : Nat) (width : Nat) (added : Nat) : grant abaye length width added → added≤3 := by
  unfold grant at *
  grind

theorem fullExtension (length : Nat) (width : Nat) (added : Nat) : grant abaye length width added → (length*(width+added)=16 ↔ added=3) := by
  unfold grant at *
  grind

end Talmud.ProjectionExtension
